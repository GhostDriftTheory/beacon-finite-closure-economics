#!/usr/bin/env python3
"""Check pointwise outcomes, reuse eligibility, and count invariants."""
import json,csv,statistics,pathlib,sys
MODES={'list_direct','list_direct_memo','list_asset','idx_direct','idx_direct_memo','idx_asset','idx_asset_memo','idx_build','idx_build_memo'}
TAGS=('pass','fail','mixed','unique','projection')
UNIFORM_MODES={f"idx_{prefix}{kind}{suffix}" for prefix in ("","uniform_") for kind in ("direct","asset") for suffix in ("","_memo")}
def check(root,repeats=5,uniform=False):
    modes=UNIFORM_MODES if uniform else MODES
    summary=[]
    for tag in TAGS:
        f=root/f'perf_{tag}.jsonl'
        rows=[json.loads(l) for l in f.read_text().splitlines()]
        oracle=rows[0]['oracle']; reuse=rows[0]['oracle_reuse']; assert len(oracle)==len(reuse)==400
        assert len(rows)==1+len(modes)*repeats
        if tag=='pass':assert oracle==[1]*400 and sum(reuse)==400
        if tag=='fail':assert oracle==[2]*400 and sum(reuse)==400
        if tag=='mixed':assert oracle==[1,3]*200 and sum(reuse)==200
        for rep in range(repeats):
            assert {r['result']['mode'] for r in rows[1:] if r['rep']==rep}==modes
        for row in rows[1:]:
            r=row['result'];mode=r['mode']
            assert r['verdicts']==oracle,(tag,mode,row['rep'])
            if 'asset' in mode:
                assert r['reuse_flags']==reuse,(tag,mode,row['rep'])
                assert r['cert_calls']==1
            else: assert not any(r['reuse_flags']) and r['cert_calls']==0
            if tag in ('pass','fail','mixed') and mode.startswith('idx_') and mode.endswith('_memo'):
                assert r['world_calls']==8 and r['context_hits']==392
            if tag=='mixed' and mode.endswith('asset_memo'):assert r['builds']==4
            if tag=='unique' and mode.endswith('asset_memo'):assert r['context_hits']==0 and r['builds']==1
        for mode in sorted(modes):
            rs=[r['result'] for r in rows[1:] if r['result']['mode']==mode]
            times=[r['elapsed_ns']/1e6 for r in rs];a=rs[0]
            summary.append(dict(workload=tag,mode=mode,median_ms=statistics.median(times),min_ms=min(times),max_ms=max(times),setup_ms=statistics.median(r['setup_ns']/1e6 for r in rs),reuse_hits=sum(a['reuse_flags']),**{k:a[k] for k in ('cert_calls','builds','units','context_hits','direct_calls','world_calls')}))
    with (root/'summary.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=summary[0].keys());w.writeheader();w.writerows(summary)
    print(f'PASS: {len(TAGS)} workloads × {len(modes)} modes × {repeats} repetitions × 400 = {len(TAGS)*len(modes)*repeats*400:,} requests')
if __name__=='__main__':check(pathlib.Path(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 5,'--uniform' in sys.argv)
