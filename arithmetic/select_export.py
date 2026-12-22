"""Find proof references for the project slice. Use exported name components as-is."""
from catalog import *
import numpy as np

def select():
    ns, codes, levels, ds, ids = catalog()
    include={'Polynomial.adjSylvester.eq_1','Polynomial.aevalTower.eq_1','Module.Basis.sumExtend.eq_1'}
    roots=set('AbcStatement Arithmetic ArithmeticProofFramework CatIsMaxOnIffTheory Comp Corollaries IntegralBoundCenCondition MulUnusedSectionVarsTheory W WittVectorDegrees hPowIdentity_7 valuationSubringInProof'.split())
    include.update(ns[i] for i in ids if ns[i].startswith(('_private.P.','_private.Q.')) or ns[i].split('.')[0] in roots)
    chosen=[i for i,(k,v,names) in enumerate(ds) if any(ns[n] in include for n in names)]
    print('declarations',len(chosen),flush=True)
    if include - {ns[n] for i in chosen for n in ds[i][2]}:raise ValueError('missing name')
    starts=set()
    provided=set()
    for i in chosen:
        k,v,marks=ds[i]
        provided.update(marks)
        assert k in ('thm','def','inductive'),k
        if k=='inductive':
            for decl in v['types']+v['ctors']:
                assert not decl['isUnsafe']
                starts.add(decl['type'])
        else:
            assert v.get('safety','safe')=='safe'
            starts.add(v['type'])
            starts.add(v['value'])
    f=(base/'expr.bin').open('rb')
    a=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
    ln=len(a)//20
    mask=bytearray(ln)
    for n in starts:mask[n]=1
    deps=set()
    read=struct.Struct('<5I').unpack_from
    for i in range(ln-1,-1,-1):
        if not mask[i]:continue
        k,x,y,z,w=read(a,i*20)
        if k==1 or 5<=k<=8:
            mask[x]=mask[y]=1
            if k>=7:mask[z]=1
        elif k==2:deps.add(x)
        elif k==9:mask[x]=1;deps.add(y)
    (base/'needed.json').write_bytes(j.dumps(sorted(deps-provided)))
    missing=sorted(ns[n] for n in deps-provided)
    print('expressions',sum(mask),'external references',len(missing),flush=True)
    print('extra P classes',sum(x.startswith('_private.P.') for x in missing))
    print('extra', [x for x in missing if x.startswith(('Corollaries.', 'Arithmetic.', '_private.P.'))][:8])
    (base/'references.json').write_bytes(j.dumps(missing))
    (base/'mask').write_bytes(mask)
    (base/'declarations.json').write_bytes(j.dumps(chosen))

if __name__=='__main__':select()
