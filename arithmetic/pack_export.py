"""Encode a proof slice for a small Lean kernel client. This script is outside the trust boundary."""
from catalog import *
import numpy as np
ns,codes,levels,ds,ids=catalog()
chosen=j.loads((base/'declarations.json').read_bytes())
mask=np.fromfile(base/'mask',dtype='uint8')
a=np.memmap(base/'expr.bin',mode='r',dtype='<u4').reshape((-1,5))
assert len(mask)==len(a)
dest=base/'slice.bin'
with dest.open('wb',buffering=1<<22) as out:
 def put(*x):out.write(struct.pack('<'+'I'*len(x),*x))
 def vec(x):put(len(x),*x)
 def string(x):
    s=x.encode('utf-8');put(len(s));out.write(s)
 put(657,1,len(codes)-1)
 for pre,part in codes[1:]:
    # Every project module has its own private scope. Flattening them
    # into one module would collapse distinct normalized private names.
    # Keep their module paths, using fresh, non-private root namespaces.
    if ns[pre]=='_private' and part in ('P','Q'):
        pre,part=0,'ImportedPrivate657'+part
    if isinstance(part,int):put(pre,0,part)
    else:put(pre,1);string(part)
 vec(j.loads((base/'needed.json').read_bytes()))
 put(len(levels)-1)
 for k,v in levels[1:]:
    if k in ('succ','param'):put(0 if k=='succ' else 1,v)
    else:
        assert k in ('imax','max')
        put(2 if k=='imax' else 3,*v)
 lits=[j.loads(l) for l in (base/'lits.jsonl').open('rb')]
 put(len(lits))
 for v in lits:
    if isinstance(v,list):put(0);vec(v)
    else:put(1);string(v)
 print('prelude',out.tell(),flush=True)
 remap=np.cumsum(mask,dtype='<u4')-1
 N=int(mask.sum())
 put(N)
 for i in range(0,len(a),500000):
    r=a[i:i+500000][mask[i:i+500000].astype(bool)]
    t=r[:,0]
    multi=(t==1)|((t>=5)&(t<=8))
    for col,sel in ((1,multi|(t==9)),(2,multi),(3,(t==7)|(t==8))):
        old=r[sel,col]
        assert mask[old].all()
        r[sel,col]=remap[old]
    out.write(r.tobytes())
 print('expressions',N,'size',out.tell(),flush=True)
 put(len(chosen))
 idx=lambda x:int(remap[x])
 for i in chosen:
    k,v,marks=ds[i]
    if k=='inductive':
        types=v['types']
        assert [t['name'] for t in types]==types[0]['all']
        put(3);vec(types[0]['levelParams']);put(types[0]['numParams'],len(types))
        for t in types:
            ct=[u for u in v['ctors'] if u['induct']==t['name']]
            assert [u['name'] for u in ct]==t['ctors']
            put(t['name'],idx(t['type']),len(ct))
            for u in ct:put(u['name'],idx(u['type']))
    else:
        assert k in ('def','thm')
        put(1 if k=='thm' else 2,v['name']);vec(v['levelParams'])
        put(idx(v['type']),idx(v['value']))
        if k=='def':
            hint=v['hints']
            if hint=='abbrev':put(0)
            elif hint=='opaque':put(1)
            else:put(2,hint['regular'])
 put(765)
 print('declarations',len(chosen),out.tell())
