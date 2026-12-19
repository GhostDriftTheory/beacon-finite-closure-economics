import json, random
from pathlib import Path
F=Path('fixtures')
def write(path,value): path.write_text(json.dumps(value,separators=(',',':'))+'\n')
def query(t,rev=(),actor='auditor'): return {'tick':t,'revoked':list(rev),'actor':actor}
for tag in ('pass','fail','mixed'):
    write(F/f'queries_{tag}.json',[query(i%8) for i in range(400)])
# 400 different support vectors, every group nonempty; same fixed policy.
base=[[10,i] for i in range(96)]
p=json.loads((F/'policy_bench_fail.json').read_text())
raw=json.dumps(dict(id='bench-unique',version=1,issuer=p['issuer'],scope=p['scope'],criterion='total',kind='fail',envelope=base,witnesses=None),separators=(',',':'))+'\n'
(F/'assets/bench-unique-1.json').write_text(raw)
p['base']=base;p['pins']=[raw];p['grants'][0]['subject']=raw
p['supports']=[dict(id=f'b{k}',fromTick=0,untilTick=2,allowed=[w for i,w in enumerate(base) if i%10!=k]) for k in range(10)]
write(F/'policy_bench_unique.json',p)
keys=list(range(1024));random.Random(4701).shuffle(keys)
write(F/'queries_unique.json',[query(0,[f'b{k}' for k in range(10) if i>>k&1]) for i in keys[:400]])
# Mixed projection, expiry, revocation, empty world, and operational rejections.
p=json.loads((F/'policy_sum_full.json').read_text())
raw=(F/'assets/quotient-1.json').read_text()
p['base']=[[0,6],[3,3],[1,1],[6,0],[4,4]]
p['supports']=[dict(id='good',fromTick=0,untilTick=1,allowed=[[1,1]]),dict(id='empty',fromTick=2,untilTick=3,allowed=[])]
p['pins']=[raw];p['grants']=[dict(action='review',actor='auditor',subject=raw,scope=p['scope'],fromTick=0,untilTick=4)]
write(F/'policy_bench_projection.json',p)
(F/'assets/bench-projection-1.json').write_text(raw)
write(F/'queries_projection.json',[query(i%5,('good',) if i%13==0 else (), 'provider' if i%7==0 else 'auditor') for i in range(400)])
