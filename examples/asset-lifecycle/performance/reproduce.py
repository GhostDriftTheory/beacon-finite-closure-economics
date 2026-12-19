#!/usr/bin/env python3
"""Recheck the pinned public verifier, companion proofs and recorded evidence.
No network access; all build products live outside the source tree.
Requires Lean 4.19.0 and Python 3.10+ (recorded Python run used 3.12.16).
"""
import argparse
import csv
import hashlib
import json
import os
import pathlib
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import zipfile

if not __debug__:
    raise RuntimeError("Run Python without -O; checks use assertions.")
sys.dont_write_bytecode = True
HERE = pathlib.Path(__file__).resolve().parent
LIFECYCLE = HERE.parent
ROOT = LIFECYCLE.parent.parent
sys.path.insert(0, str(HERE / "benchmarks"))
from validate_results import check
import delta_benchmark

UPSTREAM = {
    "AssuranceEconomics.lean": (ROOT / "AssuranceEconomics.lean", "144dcddbc21087645e6b7b0e43d51f960dee4fc63e9a43d35a230b46d6c3a70e"),
    "AssetLifecycleVerifier.lean": (LIFECYCLE / "AssetLifecycleVerifier.lean", "47e72fffc8ae226e1fafcddae1feda0e62f30c171745eabcf9f98d98c49199a3"),
    "reproduce.py": (LIFECYCLE / "reproduce.py", "f78860ebea2e1077d39a45105984a291a711b79879653e114b5d1ec600636d4e"),
    "observed_results.zip": (LIFECYCLE / "observed_results.zip", "9abd175a80b9875dfcb7af787d204d2ecb1480bcb5a8627870d23bc818539b41"),
}
MODULES = {
    "AssetPerformance": 13, "IndexedLifecycle": 15, "IndexedTrace": 4,
    "DeltaCounts": 16, "PreparedIndex": 5, "PreparedTrace": 4,
    "UniformIndex": 4,
}
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
TAGS = ("pass", "fail", "mixed", "unique", "projection")
RECORD_SHA = "19b3872da203cc04159ed024f84801632f3eb85d670fd1390af16ae93a76c2cd"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def audit(source, output, count):
    names = re.findall(r"^theorem (\w+)", source, re.M)
    lines = [line for line in output.splitlines() if line.startswith("'")]
    assert len(names) == len(lines) == count
    assert set(names) == {line.split("'")[1].split(".")[-1] for line in lines}
    for line in lines:
        if line.endswith("does not depend on any axioms"):
            continue
        m = re.search(r"depends on axioms: \[(.*)\]$", line)
        assert m and set(m[1].split(", ")) <= ALLOWED, line


def generated_runner(source, kind):
    if kind == "original":
        return "import AssetLifecycleVerifier\ndef main (args : List String) : IO UInt32 := LifecycleRuntime.cli args\n"
    module, step, head = (
        ("IndexedTrace", "IndexedTrace.stepIndexed", "") if kind == "indexed"
        else ("PreparedTrace", "PreparedTrace.stepPrepared ix", "  let ix := PreparedTrace.preparePolicy p\n")
    )
    start = source.index("def runTrace (p : Policy)")
    seg = source[start:source.index("end LifecycleRuntime", start)]
    seg = seg.replace("def runTrace", "def newTrace").replace(
        "  let mut s := initial p", head + "  let mut s := initial p").replace(
        "let out := step s action", "let out := " + step + " s action").replace(
        "def cli", "def newCli").replace("runTrace p actions", "newTrace p actions")
    return ("import " + module +
            "\nopen Lean AssuranceEconomics AssetLifecycle IndependentAssetReview LifecycleRuntime\n"
            + seg + "\ndef main (args : List String) : IO UInt32 := newCli args\n")


def recorded_data(work):
    """Verify archive bytes and primary observed results, not recorded timings as a promise."""
    archive = HERE / "observed_results.zip"
    assert digest(archive.read_bytes()) == RECORD_SHA
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        assert len(names) == len(set(names))
        data = {name: z.read(name) for name in names}
    expected = {}
    for line in data.pop("SHA256SUMS.txt").decode().splitlines():
        h, name = line.split("  ", 1)
        assert name not in expected
        expected[name] = h
    assert set(data) == set(expected)
    for name, blob in data.items():
        assert pathlib.PurePosixPath(name).is_absolute() is False
        assert ".." not in pathlib.PurePosixPath(name).parts
        assert digest(blob) == expected[name], name
    for kind in ("prepared", "uniform"):
        dest = work / ("recorded_" + kind)
        dest.mkdir()
        for tag in TAGS:
            filename = "perf_" + tag + ".jsonl"
            (dest / filename).write_bytes(data[kind + "/" + filename])
        check(dest, 5, kind == "uniform")
        assert (dest / "summary.csv").read_bytes() == data[kind + "/summary.csv"]
    runs = json.loads(data["delta_runs.json"])["runs"]
    modes = {"snapshot_direct", "snapshot_asset", "memo_direct", "memo_asset", "delta_direct", "delta_asset"}
    workloads = ("sparse_pass", "sparse_hold", "dense_hold")
    assert len(runs) == len(modes) * len(workloads) * 5
    summaries = list(csv.DictReader(data["delta_summary.csv"].decode().splitlines()))
    assert len(summaries) == len(modes) * len(workloads)
    for tag in workloads:
        oracle = [list(pair) for pair in delta_benchmark.oracle(delta_benchmark.fixture(tag))]
        rows = [r for r in runs if r["workload"] == tag]
        assert {(r["mode"], r["rep"]) for r in rows} == {(mode, i) for mode in modes for i in range(5)}
        for r in rows:
            expected = oracle if r["mode"].endswith("asset") else [[v, False] for v, _ in oracle]
            assert r["results"] == expected, (tag, r["mode"], r["rep"])
        for mode in modes:
            rs = [r for r in rows if r["mode"] == mode]
            (s,) = [s for s in summaries if s["workload"] == tag and s["mode"] == mode]
            times = [r["elapsed_ms"] for r in rs]
            assert float(s["median_ms"]) == statistics.median(times)
            assert float(s["min_ms"]) == min(times) and float(s["max_ms"]) == max(times)
            assert float(s["setup_ms"]) == statistics.median(r["setup_ms"] for r in rs)
            assert int(s["work"]) == rs[0]["work"] and int(s["memo_hits"]) == rs[0]["memo_hits"]
            assert int(s["reuse_hits"]) == sum(h for _, h in rs[0]["results"])
    print("PASS 108,000 recorded Python delta requests, exact verdicts and reuse flags", flush=True)
    return json.loads(data["trace_sha256.json"]), data


def reproduce(output, args, scratch):
    lean = os.environ.get("LEAN", "lean")
    if os.sep in lean:
        lean = str(pathlib.Path(lean).resolve())
    assert "version 4.19.0," in subprocess.check_output([lean, "--version"], text=True)
    for name, (source, expected) in UPSTREAM.items():
        assert digest(source.read_bytes()) == expected, name
    traces, record = recorded_data(scratch)
    W = scratch / "build"
    W.mkdir()
    env = {**os.environ, "LEAN_PATH": str(W)}
    for name, (source, _) in UPSTREAM.items():
        shutil.copyfile(source, W / name)
    for name in MODULES:
        shutil.copyfile(HERE / "proofs" / (name + ".lean"), W / (name + ".lean"))
    for name in ("PreparedBench.lean", "UniformBench.lean", "make_bench_fixtures.py", "delta_benchmark.py"):
        shutil.copyfile(HERE / "benchmarks" / name, W / name)

    def call(*argv, file):
        with file.open("wb") as fd:
            proc = subprocess.run([lean, "-DwarningAsError=true", *argv],
                                  cwd=W, env=env, stdout=fd, stderr=subprocess.STDOUT)
        if proc.returncode:
            print(file.read_text(errors="replace"), file=sys.stderr)
            proc.check_returncode()

    for m in ("AssuranceEconomics", "AssetLifecycleVerifier", *MODULES):
        file = output / (m + ".log")
        call("-o", m + ".olean", m + ".lean", file=file)
        if m == "AssuranceEconomics":
            assert "AXIOM AUDIT PASSED: 445 theorems; 797 safe project declarations." in file.read_text()
        if m in MODULES:
            src = (W / (m + ".lean")).read_text()
            assert not re.search(r"(?:^|\s)(?:sorry|admit|axiom|native_decide)(?:\s|$)", src)
            audit(src, file.read_text(), MODULES[m])
    assert sum(MODULES.values()) == 61
    print("PASS all 61 named performance theorems, standard axiom dependencies", flush=True)
    subprocess.run([sys.executable, "-c", 'import reproduce;from pathlib import Path;reproduce.generate_fixtures(Path("."))'], cwd=W, check=True)
    subprocess.run([sys.executable, "make_bench_fixtures.py"], cwd=W, check=True)
    # Import the pinned upstream reproducer (not this file).
    sys.path.insert(0, str(W))
    import reproduce as upstream
    archive = upstream.read_archive()
    (W / "Audit.lean").write_text("import AssetLifecycleVerifier\n" + "".join("#print axioms " + n + "\n" for n in upstream.AUDIT_NAMES))
    call("Audit.lean", file=output / "upstream_audit.log")
    assert (output / "upstream_audit.log").read_bytes() == archive["audit.txt"]
    source = (W / "AssetLifecycleVerifier.lean").read_text()
    for kind in ("original", "indexed", "prepared"):
        (W / "Runner.lean").write_text(generated_runner(source, kind))
        dest = output / (kind + "_trace")
        dest.mkdir()
        for tag in upstream.SCENARIOS:
            policy = "main" if tag == "boundary" else tag
            target = dest / (tag + ".jsonl")
            call("--run", "Runner.lean", "fixtures/policy_" + policy + ".json",
                 "fixtures/" + tag + ".json", file=target)
            assert target.read_bytes() == archive[target.name], (kind, tag)
            assert digest(target.read_bytes()) == traces[kind][target.name]
        checkroot = W / ("checks_" + kind)
        checkroot.mkdir()
        shutil.copytree(dest, checkroot / "results")
        upstream.check_results(checkroot)
    print("PASS nine traces, all 60 actions, three implementations byte-identical", flush=True)
    if args.benchmark:
        for kind, module in (("prepared", "PreparedBench"), ("uniform", "UniformBench")):
            dest = output / kind
            dest.mkdir()
            for tag in TAGS:
                call("--run", module + ".lean", "fixtures/policy_bench_" + tag + ".json",
                     "fixtures/assets/bench-" + tag + "-1.json", "fixtures/queries_" + tag + ".json",
                     str(args.repeats), file=dest / ("perf_" + tag + ".jsonl"))
                # Compare the independent original-implementation oracle with the recorded one.
                first = (dest / ("perf_" + tag + ".jsonl")).read_text().splitlines()[0]
                observed_first = record[kind + "/perf_" + tag + ".jsonl"].decode().splitlines()[0]
                assert json.loads(first) == json.loads(observed_first), (kind, tag)
            check(dest, args.repeats, kind == "uniform")
        subprocess.run([sys.executable, "delta_benchmark.py", "--output", str(output),
                        "--repeats", str(args.repeats)], cwd=W, check=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--benchmark", action="store_true", help="rerun timed workloads; may take several minutes")
    ap.add_argument("--output", type=pathlib.Path, help="new directory for replay and timing output")
    ap.add_argument("--repeats", type=int, default=5)
    args = ap.parse_args()
    if args.repeats < 1:
        ap.error("--repeats must be positive")
    with tempfile.TemporaryDirectory(prefix="assurance-performance-") as tmp:
        scratch = pathlib.Path(tmp)
        output = args.output.resolve() if args.output else scratch / "results"
        output.mkdir(parents=True, exist_ok=False)
        reproduce(output, args, scratch)


if __name__ == "__main__":
    main()
