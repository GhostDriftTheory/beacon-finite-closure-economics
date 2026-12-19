#!/usr/bin/env python3
"""Synthetic sparse/dense evidence-event benchmark (Python, not Lean speed).
Both direct and reuse paths can use the same event deltas or exact bitmap
snapshot/memo. Fixed universe and authentic-in-model events only.
"""
import argparse,csv,json,random,statistics,time,platform
from pathlib import Path
PASS,FAIL,HOLD,INC=1,2,3,4
def verdict(p,n):return HOLD if p and n else PASS if p else FAIL if n else INC
def mask(xs):
    z=0
    for i in xs:z|=1<<i
    return z
def fixture(name,n=4096,m=48,q=1200):
    rng=random.Random(47012);size=8 if name.startswith('sparse') else n//4
    blocks=[tuple(sorted(rng.sample(range(n),size))) for _ in range(m)]
    positives=set(range(n)) if name.endswith('pass') else set(range(0,n,2))
    bad=set() if name.endswith('pass') else set(blocks[0][:2])
    env=set(range(n))-set(blocks[0][:2]) if name.endswith('pass') else set()
    kind=PASS if name.endswith('pass') else HOLD
    witnesses=() if kind==PASS else (next(w for w in blocks[1] if w%2==0),next(w for w in blocks[2] if w%2==1))
    events=[];active=set()
    for t in range(q):
        # Exactly one toggle, known from authenticated synthetic event stream.
        j=rng.randrange(m)
        add=j not in active
        (active.add if add else active.remove)(j)
        events.append((j,add,t%19!=0))
    return n,blocks,positives,bad,env,kind,witnesses,events

def oracle(f):
    n,blocks,pos,bad,env,kind,wit,events=f
    b=[set(x) for x in blocks];active=set();out=[]
    for j,add,auth in events:
        (active.add if add else active.remove)(j)
        x=set(range(n))
        for k in active:x.difference_update(b[k])
        gate=auth and not (x&bad)
        direct=verdict(bool(x&pos),bool(x-pos)) if gate else 0
        hit=gate and (bool(x) and x<=env if kind==PASS else all(w in x for w in wit))
        if hit:assert direct==kind
        out.append((direct,hit))
    return out

def run(f,mode):
    n,blocks,pos,bad,env,kind,wit,events=f
    asset=mode.endswith('asset');delta=mode.startswith('delta');memoized=mode.startswith('memo')
    start=time.perf_counter_ns()
    active=0;memo={};out=[];work=hits=0;directs=0
    # Prepare both sides' exact index, but no unnecessary asset index on direct side.
    full=(1<<n)-1
    if delta:
        ct=[0]*n
        pflag=[i in pos for i in range(n)];bflag=[i in bad for i in range(n)]
        aflag=[i not in env for i in range(n)] if asset and kind==PASS else None
        positives=len(pos);negatives=n-positives;badcount=len(bad);outside=n-len(env) if aflag is not None else 0
        total=n
    else:
        bm=[mask(x) for x in blocks];pm=mask(pos);dm=mask(bad);em=mask(env) if asset and kind==PASS else 0;wm=mask(wit)
    setup=time.perf_counter_ns()-start
    for j,add,auth in events:
        if add:
            assert not active>>j&1;active|=1<<j
        else:
            assert active>>j&1;active^=1<<j
        reuse=False
        if delta:
            sign=1 if add else -1
            for w in blocks[j]:
                prev=ct[w];ct[w]+=sign;assert ct[w]>=0
                # Only crossings of zero change the possible-world set.
                change=(ct[w]==0)-(prev==0)
                if change:
                    total+=change
                    positives+=change*pflag[w]
                    negatives+=change*(not pflag[w])
                    badcount+=change*bflag[w]
                    if aflag is not None:outside+=change*aflag[w]
                work+=1
            gate=auth and badcount==0
            reuse=asset and gate and (total>0 and outside==0 if kind==PASS else all(ct[w]==0 for w in wit))
            v=kind if reuse else verdict(positives,negatives) if gate else 0
            if gate and not reuse:directs+=1
        else:
            # Cache mathematical context only. Current auth remains outside.
            cached=memo.get(active) if memoized else None
            if cached is None:
                z=full
                b=active
                while b:
                    bit=b&-b;z&=full^bm[bit.bit_length()-1];b^=bit;work+=1
                allowed=not(z&dm)
                mathematical=asset and allowed and (bool(z) and not(z&(full^em)) if kind==PASS else z&wm==wm)
                value=kind if mathematical else verdict(bool(z&pm),bool(z&(full^pm))) if allowed else 0
                if allowed and not mathematical:directs+=1
                cached=(value,mathematical)
                if memoized:memo[active]=cached
            else:hits+=1
            v,reuse=cached
            if not auth:v=0;reuse=False
        out.append((v,reuse))
    return dict(elapsed_ms=(time.perf_counter_ns()-start)/1e6,setup_ms=setup/1e6,work=work,memo_hits=hits,direct_evaluations=directs,results=out)
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output',default='results');ap.add_argument('--repeats',type=int,default=5);args=ap.parse_args();assert __debug__
    modes=['snapshot_direct','snapshot_asset','memo_direct','memo_asset','delta_direct','delta_asset']
    rows=[];summary=[]
    for name in ('sparse_pass','sparse_hold','dense_hold'):
        f=fixture(name);expected=oracle(f)
        print(name,'oracle histogram',{v:sum(x==v for x,_ in expected) for v in range(5)},'reuse',sum(y for _,y in expected),flush=True)
        if name!='dense_hold':assert 0<sum(y for _,y in expected)<len(expected)
        for rep in range(args.repeats):
            for mode in modes[rep%6:]+modes[:rep%6]:
                row=run(f,mode)
                assert [v for v,_ in row['results']]==[v for v,_ in expected]
                if mode.endswith('asset'):assert row['results']==expected
                rows.append(dict(workload=name,mode=mode,rep=rep,**row))
        for mode in modes:
            rs=[r for r in rows if r['workload']==name and r['mode']==mode]
            s=dict(workload=name,mode=mode,median_ms=statistics.median(r['elapsed_ms'] for r in rs),min_ms=min(r['elapsed_ms'] for r in rs),max_ms=max(r['elapsed_ms'] for r in rs),setup_ms=statistics.median(r['setup_ms'] for r in rs),work=rs[0]['work'],memo_hits=rs[0]['memo_hits'],reuse_hits=sum(h for _,h in rs[0]['results']))
            summary.append(s);print(s,flush=True)
    F=Path(args.output);F.mkdir(exist_ok=True)
    (F/'delta_runs.json').write_text(json.dumps(dict(python=platform.python_version(),runs=rows),separators=(',',':'))+'\n')
    with (F/'delta_summary.csv').open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=summary[0].keys());w.writeheader();w.writerows(summary)
    print('PASS',len(rows)*1200,'requests, exact verdicts and asset reuse flags')
if __name__=='__main__': main()
