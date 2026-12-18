#!/usr/bin/env python3
"""
Copyright © 2026 AI Assurance, Inc. All rights reserved.
No patent license is granted by this publication. No copyright license is granted
beyond rights required by applicable law or GitHub's Terms of Service.

Synthetic research example: no production data or implementation. The source,
policies and event observations are included for research reproducibility only.

Reproduce the public numerical model using Lean 4.19.0 and Python 3.9+ (stdlib).
No network requests, no repository writes by default. The temporary build also
generates all input fixtures. Run from any directory:
  python3 examples/asset-lifecycle/reproduce.py
  python3 examples/asset-lifecycle/reproduce.py --benchmark
To use a pinned upstream snapshot outside the repository:
  python3 reproduce.py --upstream /path/to/AssuranceEconomics.lean
To preserve the new logs, specify --output DIRECTORY (must not already exist).
"""
import argparse
import collections
import hashlib
import json
import os
import pathlib
import re
import shutil
import statistics
import subprocess
import tempfile
import time
import zipfile

HERE = pathlib.Path(__file__).resolve().parent
UPSTREAM_SHA256 = "144dcddbc21087645e6b7b0e43d51f960dee4fc63e9a43d35a230b46d6c3a70e"
ARCHIVE_SHA256 = "9abd175a80b9875dfcb7af787d204d2ecb1480bcb5a8627870d23bc818539b41"
SCENARIOS = (
    "main", "boundary", "sum_total", "sum_full", "missing_candidate",
    "fail_only", "inconsistent", "no_evidence", "repinned",
)
AUDIT_NAMES = (
    "LifecycleRuntime.certify_accept_iff",
    "LifecycleRuntime.certificate_intrinsic",
    "LifecycleRuntime.cacheLookup_exact",
    "LifecycleRuntime.world_exact",
    "LifecycleRuntime.subset_self",
    "LifecycleRuntime.menuOK_equivalent",
    "LifecycleRuntime.base_port_restricts",
    "LifecycleRuntime.base_menu_stable",
    "LifecycleRuntime.reusable_iff",
    "LifecycleRuntime.reusable_exact",
    "LifecycleRuntime.runtime_transports_menu",
    "LifecycleRuntime.isPass_iff",
    "LifecycleRuntime.eligible_sound",
    "LifecycleRuntime.live_loss_expands",
    "LifecycleRuntime.duties_clear_exact",
    "LifecycleRuntime.enrollment_fresh",
    "LifecycleRuntime.enrollment_new_and_old",
    "LifecycleRuntime.enrollment_refines",
    "LifecycleRuntime.enrollment_origin",
    "LifecycleRuntime.assign_refines",
    "LifecycleRuntime.discharge_refines",
    "LifecycleRuntime.review_enrolls",
    "LifecycleRuntime.review_no_implicit_close",
    "LifecycleRuntime.review_resets_execution",
    "LifecycleRuntime.final_exact",
    "LifecycleRuntime.final_numeric_sound",
    "LifecycleRuntime.step_removal_requires_closure",
    "LifecycleRuntime.successful_finalization",
    "LifecycleRuntime.certify_exact",
    "LifecycleRuntime.proposed_asset_exact",
    "LifecycleRuntime.actual_review_sound",
    "LifecycleRuntime.actual_review_creates_duty",
    "LifecycleRuntime.actual_advance_reassesses",
    "LifecycleRuntime.review_new_origin",
    "LifecycleRuntime.actual_close_exact",
    "LifecycleRuntime.wrong_actor_cannot_close",
    "LifecycleRuntime.actual_execute_requires_gates",
    "LifecycleRuntime.actual_effect_requires_execution",
    "LifecycleRuntime.permit_is_current_and_bound",
    "LifecycleRuntime.newly_recorded_effect",
    "LifecycleRuntime.newly_recorded_execution",
    "LifecycleRuntime.reviewed_identity",
    "LifecycleRuntime.step_epoch_monotone",
    "LifecycleRuntime.step_keeps_old_origin",
    "LifecycleRuntime.no_closures_preserve_pending",
    "LifecycleRuntime.execution_trace_provenance",
    "LifecycleRuntime.effect_trace_provenance",
    "LifecycleRuntime.finalized_trace_has_actions",
    "LifecycleRuntime.finalized_trace_ordered",
    "LifecycleRuntime.strict_saving_exact",
    "LifecycleRuntime.zero_hits_no_strict_saving",
    "LifecycleRuntime.no_cheaper_hit_no_strict_saving",
    "LifecycleRuntime.buildAsset_valid",
    "LifecycleRuntime.buildAsset_agrees_direct",
    "LifecycleRuntime.rebuild_qualified_eq_direct",
    "LifecycleRuntime.rebuild_size_verdict",
    "LifecycleRuntime.cached_success_direct_equal",
    "LifecycleRuntime.directMemo_sound",
    "LifecycleRuntime.repeated_has_prior_exact_raw",
    "LifecycleRuntime.rejected_not_recorded",
)

def generate_fixtures(P):
    """Synthetic asset issuer + separately declared verifier policies."""
    F=P/"fixtures"; F.mkdir(exist_ok=True)
    A=F/"assets"; A.mkdir(exist_ok=True)
    def dump(x): return json.dumps(x,ensure_ascii=False,separators=(",",":"))
    def write(name,x): (F/name).write_text(dump(x)+"\n",encoding="utf-8")
    scope="toy-ledger-2026"; issuer="provider"; aud="auditor"
    lo=[2,2]; lo2=[3,3]; hi=[4,4]; collide=[0,6]
    base=[lo,lo2,hi,collide]
    def doc(name,version,kind,envelope,witnesses=None,criterion="total"):
        d=dict(id=name,version=version,issuer=issuer,scope=scope,criterion=criterion,kind=kind,envelope=envelope,witnesses=witnesses)
        raw=dump(d)+"\n"; (A/(name+"-"+str(version)+".json")).write_text(raw,encoding="utf-8")
        return raw, "fixtures/assets/"+name+"-"+str(version)+".json"
    v1,p1=doc("pass",1,"pass",[lo,lo2]); v2,p2=doc("pass",2,"pass",[lo2])
    h1,ph1=doc("hold",1,"hold",[],[lo,hi]); h2,ph2=doc("hold",2,"hold",[],[lo2,hi])
    q,pq=doc("quotient",1,"pass",[collide,lo2])
    bad,pbad=doc("wrong",1,"pass",[hi])
    # Exact byte binding is intentionally stricter than semantic equivalence.
    tamper=json.loads(v2); tamper["envelope"]=[lo,lo2]
    (A/"tampered.json").write_text(dump(tamper)+"\n")
    (A/"badjson.json").write_text("{not json")
    def e(id,start,end,allowed): return dict(id=id,fromTick=start,untilTick=end,allowed=allowed)
    def g(action,actor,subject,start=0,end=20): return dict(action=action,actor=actor,subject=subject,scope=scope,fromTick=start,untilTick=end)
    def receipt(i,owner,token,**kw):
        r=dict(source=i,owner=owner,anchor=scope,origin=i+3,assetRaw=v2,epoch=9,token=token,fromTick=4,untilTick=5)
        return r|kw
    def cmd(k,**kw): return {k:kw}
    def review(path,actor=aud): return cmd("reviewFile",path=path,actor=actor)
    def act(k,actor): return cmd(k,actor=actor)
    def close(r,actor=None): return cmd("discharge",actor=actor or r["owner"],permit=r)
    def assign(i,actor,recipient): return cmd("assign",source=i,actor=actor,recipient=recipient)
    def advance(t): return cmd("advance",tick=t)
    def make_policy(proj,menu,supports,pins,grants,receipts=None,worlds=base):
        return dict(scope=scope,issuer=issuer,reviewers=[aud],owners=["alice","bob"],initialOwner="alice",
            criterion="total",menu=menu,projection=proj,base=worlds,supports=supports,pins=pins,grants=grants,receipts=receipts or [])
    grants=[g("review",aud,v1,end=4),g("review",aud,v2,end=5),g("review",aud,h1),g("review",aud,h2),
        g("review",issuer,v2),g("review",aud,bad),g("assign","alice","0:bob"),g("revoke","controller","initial")]
    for raw in [v1,v2]:
        grants += [g("execute","executor",raw),g("effect","observer",raw),g("finalize","finisher",raw)]
    receipts=[receipt(i,"bob" if i==0 else "alice",f"r{i}") for i in range(6)]
    wrong=[receipt(0,"alice","old-owner"),receipt(0,"bob","wrong-origin",origin=99),
           receipt(0,"bob","wrong-anchor",anchor="elsewhere"),receipt(0,"bob","expired",fromTick=0,untilTick=4),
           receipt(0,"bob","old-epoch",epoch=8),receipt(0,"bob","old-asset",assetRaw=v1)]
    grants += [g("close",r["owner"],r["token"]) for r in receipts+wrong]
    supports=[e("initial",0,2,[lo,lo2]),e("broad",2,4,base),e("witness-loss",3,4,[lo2,hi,collide]),e("renewed",4,7,[lo2])]
    pol=make_policy("identity",["total","first","second"],supports,[v1,v2,h1,h2,bad],grants,receipts+wrong)
    write("policy_main.json",pol)
    main=[
     review(p1),review(p1),act("effect","observer"),act("execute","executor"),act("finalize","finisher"),
     act("effect","observer"),act("finalize","finisher"),advance(2),review(ph1),advance(3),review(ph2),advance(4),
     review(p2,issuer),review(p2),# epoch=9
     assign(0,"bob","alice"),assign(0,"alice","bob"),act("execute","executor"),act("finalize","finisher"),
     *[close(r) for r in wrong],close(receipts[0],"alice"),close(receipts[0]),close(receipts[0]),
     *[close(r) for r in receipts[1:]],act("effect","observer"),act("execute","wrong"),
     act("execute","executor"),act("effect","observer"),act("finalize","finisher"),
     advance(5),act("finalize","finisher"),advance(4)]
    write("main.json",main)
    write("boundary.json",[
     review(p1),review("fixtures/assets/tampered.json"),review("fixtures/assets/badjson.json"),
     review("fixtures/assets/missing.json"),review(pbad),
     review(p1,issuer),review(p1),cmd("revoke",id="initial",actor="wrong"),
     cmd("revoke",id="initial",actor="controller"),cmd("revoke",id="initial",actor="controller")])
    for tag,menu in [("sum_total",["total"]),("sum_full",["total","first","second"]),("missing_candidate",["first"])]:
        write("policy_"+tag+".json",make_policy("sum",menu,[e("support",0,10,[collide,lo2])],[q],[g("review",aud,q)],worlds=[collide,lo2]))
        write(tag+".json",[review(pq),review(pq)])
    print("fixtures generated")

    # Independent snapshot benchmark: eight exact contexts, repeated in round robin.
    pass_worlds=[[i,j] for i in range(7) for j in range(7-i)]
    big_fail=[[10,i] for i in range(192)]
    for tag,ws,kind,mixed in [("pass",pass_worlds,"pass",False),("fail",big_fail,"fail",False),("mixed",pass_worlds,"pass",True)]:
        raw,path=doc("bench-"+tag,1,kind,ws)
        bw=ws+([hi] if mixed else [])
        ev=[]
        for t in range(8):
            allowed=[w for j,w in enumerate(ws) if j%8!=t]
            if mixed and t%2==1: allowed=allowed+[hi]
            ev.append(e(f"e{t}",t,t+1,allowed))
        write(f"policy_bench_{tag}.json",make_policy("identity",["total","first","second"],ev,[raw],[g("review",aud,raw)],worlds=bw))

    # Four-valued semantics and separation from operational rejection.
    fail,pfail=doc("fail",1,"fail",[hi])
    inc,pinc=doc("inconsistent",1,"inconsistent",[])
    for tag,raw,path,ws,sups in [
        ("fail_only",fail,pfail,[hi],[e("support",0,2,[hi])]),
        ("inconsistent",inc,pinc,base,[e("contradiction",0,2,[])]),
        ("no_evidence",v1,p1,[lo,lo2],[]),
        ("repinned", (A/"tampered.json").read_text(), "fixtures/assets/tampered.json",[lo,lo2],[e("support",0,2,[lo,lo2])])]:
        write("policy_"+tag+".json",make_policy("identity",["total","first","second"],sups,[raw],
              [g("review",aud,raw if tag!="repinned" else v2)],worlds=ws))
        write(tag+".json",[review(path)])

def check_results(P, benchmark=False):
    """Replay checks over actual Lean JSONL output, not another verifier."""
    R=P/"results"
    def rows(tag): return [json.loads(x) for x in (R/(tag+".jsonl")).read_text().splitlines()]
    scenarios=["main","boundary","sum_total","sum_full","missing_candidate","fail_only","inconsistent","no_evidence","repinned"]
    allrows={k:rows(k) for k in scenarios}
    checks=0
    def ck(cond,msg):
        nonlocal checks
        assert cond,msg
        checks+=1
    for k,rs in allrows.items():
        history=[]; old=None
        for num,r in enumerate(rs,1):
            ck(r["seq"]==num,(k,num,"sequence"))
            if r["qualified"]:
                ck(r["assetVerdict"]==r["directDiagnostic"],(k,num,"sound"))
            if r["eligible"]: ck(r["qualified"] and r["assetVerdict"]=="PASS" and bool(r["liveEvidence"]),(k,num,"eligible"))
            if "reviewFile" in r["input"]:
                raw=r["readRaw"]; n=history.count(raw) if raw is not None else 0
                ck(r["priorQualifiedReviews"]==n and r["actualRepeat"]==(n>0 and r["accepted"]),(k,num,"history"))
                if r["accepted"]:
                    ck(raw is not None,(k,num,"actual read"))
                    history.append(raw)
            if old:
                ck(r["epoch"]>=old["epoch"] and r["tick"]>=old["tick"],(k,num,"clock"))
                for source,origin in old["origins"]:
                    ck(dict(r["origins"])[source]==origin,(k,num,"immutable origin"))
                removed=set(old["pending"])-set(r["pending"])
                if removed:
                    ck(r["accepted"] and "discharge" in r["input"] and removed=={r["input"]["discharge"]["permit"]["source"]},(k,num,"exact discharge"))
                if r["epoch"]>old["epoch"]:
                    ck(r["executedEpoch"] is None and r["effectedEpoch"] is None,(k,num,"stale gates"))
            if r["reason"]=="finalized":
                ck(r["eligible"] and not r["pending"] and r["executedEpoch"]==r["epoch"]==r["effectedEpoch"],(k,num,"finalized"))
            old=r
    m={r["seq"]:r for r in allrows["main"]}
    ck(m[1]["eligible"] and m[2]["actualRepeat"] and m[2]["cacheHit"],"actual reuse")
    ck(m[3]["reason"]=="effect_denied" and m[5]["reason"]=="finalization_denied" and m[7]["reason"]=="finalized","gate order")
    ck(m[8]["directDiagnostic"]=="HOLD" and m[8]["applicable"] is False and m[8]["pending"]==[0],"expiry")
    ck(m[9]["qualified"] and m[9]["assetVerdict"]=="HOLD" and not m[9]["eligible"],"qualified HOLD")
    ck(m[10]["directDiagnostic"]=="HOLD" and m[10]["applicable"] is False and not m[10]["qualified"],"lost witness")
    ck(m[11]["qualified"] and m[11]["assetVerdict"]=="HOLD","new witness")
    ck(m[12]["directDiagnostic"]=="PASS" and not m[12]["qualified"],"recovery not automatic")
    ck(not m[13]["accepted"] and not m[13]["reviewRole"] and m[13]["certifiedNow"],"provider cannot review")
    ck(m[14]["accepted"] and m[14]["cacheHit"] and not m[14]["actualRepeat"] and m[14]["pending"]==list(range(6)),"cache hit not historical reuse")
    ck(m[14]["origins"]==[[i,i+3] for i in range(6)],"source origin is assessment epoch")
    ck(not m[15]["accepted"] and m[16]["accepted"] and dict(m[16]["owners"])[0]=="bob","transfer")
    ck(not m[17]["accepted"] and not m[18]["accepted"],"pending blocks")
    ck(all(not m[i]["accepted"] for i in range(19,26)),"receipt anomalies")
    ck(m[26]["pending"]==list(range(1,6)) and not m[27]["accepted"] and m[32]["pending"]==[],"exact closure")
    ck(m[37]["reason"]=="finalized" and m[38]["pending"]==[6] and not m[39]["accepted"] and not m[40]["accepted"],"expiration after finalization")
    b=allrows["boundary"]
    ck(all(not r["accepted"] for r in b[1:6]),"tamper, malformed, absent, bad proof, provider")
    ck(b[3]["readError"] is not None,"missing actual file")
    ck(b[6]["actualRepeat"] and b[6]["cacheHit"],"reuse old exact file")
    ck(not b[7]["accepted"] and b[8]["accepted"] and b[8]["directDiagnostic"]=="HOLD" and not b[9]["accepted"],"revocation")
    ck(all(r["qualified"] and r["eligible"] for r in allrows["sum_total"]),"sum total preserves")
    ck(all(not r["qualified"] and not r["menuOK"] and r["directDiagnostic"]=="PASS" for r in allrows["sum_full"]),"all candidates required")
    ck(all(not r["qualified"] for r in allrows["missing_candidate"]),"selected criterion omitted")
    for lab,v in [("fail_only","FAIL"),("inconsistent","INCONSISTENT")]:
        r=allrows[lab][0]
        ck(r["accepted"] and r["assetVerdict"]==v and not r["eligible"] and r["pending"]==[0],lab)
    r=allrows["no_evidence"][0]
    ck(r["qualified"] and not r["eligible"] and not r["liveEvidence"],"no evidence")
    r=allrows["repinned"][0]
    ck(r["certifiedNow"] and not r["reviewGrant"] and not r["accepted"],"repinning does not grant authority")
    print(f"PASS: {len(scenarios)} scenarios, {sum(map(len,allrows.values()))} action events, {checks} assertions")
    # Benchmark comparisons include full verdict lists (not merely sum checksums).
    benchmarks_present=all((R/f"bench_{t}.jsonl").exists() for t in ("pass","fail","mixed"))
    if benchmark: ck(benchmarks_present,"benchmark files required")
    if benchmarks_present:
        summary={}
        for t in ("pass","fail","mixed"):
            modes=collections.defaultdict(list); history=rows("bench_"+t)
            ck(len(history)==25 and all("outcomes" in x["result"] for x in history),(t,"complete benchmark"))
            seq=history[0]["result"]["outcomes"]
            ck(seq==([1]*400 if t=="pass" else [2]*400 if t=="fail" else [1,3]*200),(t,"expected exact outcomes"))
            for r in history:
                a=r["result"]; ck(a["outcomes"]==seq and not a["rejected"],(t,a["mode"],"pointwise benchmark equality"))
                modes[a["mode"]].append(a)
            ck(set(modes)=={"direct","direct_memo","direct_build","asset_cold","asset_cache"} and all(len(q)==5 for q in modes.values()),(t,"all methods and repeats"))
            for m,qs in modes.items():
                for q in qs:
                    ck(q["queries"]==400,(t,m,"queries"))
                    if m=="direct_build": ck(q["buildCalls"]==400,(t,m,"build count"))
                    if m=="direct_memo": ck(q["directCalls"]==8 and q["directContextHits"]==392,(t,m,"memo counts"))
                    if m=="asset_cache":
                        ck(q["certifyCalls"]==1 and q["certCacheHits"]==399,(t,m,"cache counts"))
                        ck(q["fallbackCalls"]==q["buildCalls"]==(200 if t=="mixed" else 0),(t,m,"actual fallback builds"))
                    if m=="asset_cold": ck(q["certifyCalls"]==400 and q["fallbackCalls"]==q["buildCalls"]==(200 if t=="mixed" else 0),(t,m,"cold counts"))
            summary[t]={m:dict(median_ms=round(statistics.median(q["elapsed_ns"]/1e6 for q in qs),3),
                               min_ms=round(min(q["elapsed_ns"]/1e6 for q in qs),3),
                               max_ms=round(max(q["elapsed_ns"]/1e6 for q in qs),3),
                               **{k:qs[0][k] for k in ("queries","certifyCalls","certCacheHits","directCalls","directContextHits","fallbackCalls","reuseAccepted","buildCalls","materializedUnits")})
                          for m,qs in modes.items()}
        ck(len(summary)==3,"all workloads")
        if len(summary)==3:
            (R/"benchmark_summary.json").write_text(json.dumps(summary,indent=2)+"\n")
            print("PASS: 3 workloads × 5 methods × 5 repetitions, pointwise equality")
            print(json.dumps(summary,indent=2))

def read_archive():
    """Check the recorded evidence archive against its published digest."""
    path = HERE / "observed_results.zip"
    if hashlib.sha256(path.read_bytes()).hexdigest() != ARCHIVE_SHA256:
        raise ValueError("observed_results.zip SHA-256 mismatch")
    with zipfile.ZipFile(path) as archive:
        members = {name: archive.read(name) for name in archive.namelist()}
    manifest = members.pop("SHA256SUMS.txt").decode("utf-8")
    expected = {name: digest for digest, name in (line.split("  ", 1) for line in manifest.splitlines())}
    assert members.keys() == expected.keys(), "archive manifest does not cover every file"
    for name, blob in members.items():
        assert hashlib.sha256(blob).hexdigest() == expected[name], name
    print("Recorded synthetic evidence archive SHA-256 verified")
    return members

def audit_output(audit):
    lines=audit.decode("utf-8").strip().splitlines()
    assert len(lines)==len(AUDIT_NAMES)==60, len(lines)
    for name,line in zip(AUDIT_NAMES,lines):
        assert line.startswith(f"'{name}' "), line
        if line.endswith("does not depend on any axioms"): continue
        m=re.search(r"depends on axioms: \[(.*)\]$",line)
        assert m and set(m.group(1).split(", ")) <= {"propext","Quot.sound","Classical.choice"}, line
    print("PASS: all 60 named new theorem axiom dependencies are standard")

def run(args):
    if not __debug__:
        raise RuntimeError("Run Python without -O; checks use assertions.")
    start=time.monotonic()
    upstream=args.upstream.resolve()
    assert hashlib.sha256(upstream.read_bytes()).hexdigest()==UPSTREAM_SHA256, "wrong public AssuranceEconomics.lean snapshot"
    lean=os.environ.get("LEAN","lean")
    if os.sep in lean:
        lean=str(pathlib.Path(lean).resolve())
    version=subprocess.check_output([lean,"--version"],text=True)
    print(version.rstrip())
    assert "version 4.19.0," in version, "Lean 4.19.0 required"
    print("Public source SHA-256 verified")
    archived=read_archive()
    with tempfile.TemporaryDirectory(prefix="assurance-lifecycle-") as temp:
        work=pathlib.Path(temp)
        env={**os.environ,"LEAN_PATH":str(work)}
        shutil.copyfile(upstream,work/"AssuranceEconomics.lean")
        shutil.copyfile(HERE/"AssetLifecycleVerifier.lean",work/"AssetLifecycleVerifier.lean")
        model=(work/"AssetLifecycleVerifier.lean").read_text(encoding="utf-8")
        assert not re.search(r"(?:^|\s)(?:sorry|admit|axiom|native_decide)(?:\s|$)",model), "unapproved proof escape keyword"
        def call(*cmd, target=None):
            argv=[lean,"-DwarningAsError=true",*cmd]
            if target is None:
                subprocess.run(argv,cwd=work,env=env,check=True)
            else:
                with open(target,"wb") as fd:
                    subprocess.run(argv,cwd=work,env=env,check=True,stdout=fd)
        call("-o","AssuranceEconomics.olean","AssuranceEconomics.lean")
        call("-o","AssetLifecycleVerifier.olean","AssetLifecycleVerifier.lean")
        (work/"Audit.lean").write_text("import AssetLifecycleVerifier\n"+"".join("#print axioms "+n+"\n" for n in AUDIT_NAMES),encoding="utf-8")
        call("Audit.lean",target=work/"audit.txt")
        audit=(work/"audit.txt").read_bytes()
        audit_output(audit)
        assert audit==archived["audit.txt"], "named axiom audit differs from the recorded run"
        (work/"Runner.lean").write_text("import AssetLifecycleVerifier\ndef main (args : List String) : IO UInt32 := LifecycleRuntime.cli args\n",encoding="utf-8")
        (work/"Benchmark.lean").write_text("import AssetLifecycleVerifier\ndef main (args : List String) : IO UInt32 := LifecycleRuntime.benchMain args\n",encoding="utf-8")
        generate_fixtures(work)
        results=work/"results"
        results.mkdir()
        for key in SCENARIOS:
            policy="main" if key=="boundary" else key
            target=results/(key+".jsonl")
            call("--run","Runner.lean",f"fixtures/policy_{policy}.json",f"fixtures/{key}.json",target=target)
            # Exact match of synthetic traces; no matching of benchmark timings.
            assert target.read_bytes()==archived[target.name], f"recorded trace mismatch: {key}"
        print("PASS: all 9 real Lean traces match the recorded bytes")
        if args.benchmark:
            for key in ("pass","fail","mixed"):
                call("--run","Benchmark.lean",f"fixtures/policy_bench_{key}.json",f"fixtures/assets/bench-{key}-1.json","400",target=results/f"bench_{key}.jsonl")
        check_results(work,args.benchmark)
        if not args.benchmark:
            # Independently check the recorded pointwise benchmark outcomes.
            recorded=work/"recorded"
            (recorded/"results").mkdir(parents=True)
            for name,data in archived.items():
                if name.endswith(".jsonl"):
                    (recorded/"results"/name).write_bytes(data)
            print("Checking recorded benchmark data (timings are not rerun):")
            check_results(recorded,True)
        if args.output:
            output=args.output.resolve()
            output.mkdir(parents=True,exist_ok=False)
            shutil.copyfile(work/"audit.txt",output/"audit.txt")
            shutil.copytree(results,output/"results")
            shutil.copytree(work/"fixtures",output/"fixtures")
            print(f"New output preserved in {output}")
    print(f"PASS: clean build, proof audit, real Lean replay and benchmark checks ({time.monotonic()-start:.1f}s)")

if __name__=="__main__":
    ap=argparse.ArgumentParser(description="Reproduce the public assurance-asset lifecycle example.")
    ap.add_argument("--upstream",type=pathlib.Path,default=HERE.parent.parent/"AssuranceEconomics.lean")
    ap.add_argument("--benchmark",action="store_true",help="rerun the 30,000-request benchmark; timings vary")
    ap.add_argument("--output",type=pathlib.Path,help="new directory for generated synthetic inputs and outputs")
    run(ap.parse_args())
