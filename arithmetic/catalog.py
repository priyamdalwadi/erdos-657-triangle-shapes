from pathlib import Path
import sys,struct,collections,mmap
base=Path(__file__).resolve().parents[2]/'tmp'/'lean657'/'uniform'
sys.path.insert(0,str(base/'packages'))
import orjson as j
def catalog():
    names=['']
    codes=[None]
    levels=[None]
    decls=[]
    ids={}
    for line in (base/'index.jsonl').open('rb'):
        o=j.loads(line)
        if 'in' in o:
            v=o.get('str',o.get('num')); pre=v['pre']; part=v.get('str',v.get('i'))
            assert len(names)==o['in']
            names.append((names[pre]+'.' if pre else '')+str(part))
            codes.append((pre,part))
        elif 'il' in o:
            assert len(levels)==o.pop('il')
            levels.append(next(iter(o.items())))
        elif 'meta' not in o:
            typ,v=next(iter(o.items()))
            lst=[u['name'] for k in ['types','ctors','recs'] for u in v[k]] if typ=='inductive' else [v['name']]
            for i in lst:ids[i]=len(decls)
            decls.append((typ,v,lst))
    return names,codes,levels,decls,ids
