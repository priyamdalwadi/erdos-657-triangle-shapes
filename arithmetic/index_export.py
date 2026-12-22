"""Index the proof terms exported by MIT. Reject changes to the pinned export."""
from pathlib import Path
import sys, io, hashlib, struct
base=Path(__file__).resolve().parents[2]/'tmp'/'lean657'/'uniform'
sys.path.insert(0,str(base/'packages'))
import zstandard as zs, orjson as j

def run():
    stream=io.BufferedReader(zs.ZstdDecompressor().stream_reader((base/'mordell.ndjson.zst').open('rb')),4194304)
    sha=hashlib.sha256()
    for b in iter(lambda:stream.read(1<<22),b''):
        sha.update(b)
    print(sha.hexdigest(),flush=True)
    if sha.hexdigest()!='6f8e41bfa4af964d483d33a6ccd126b1250af926fc7b31a8450f04e7cc6e825e':
        raise ValueError('Unrecognized export')
    stream=io.BufferedReader(zs.ZstdDecompressor().stream_reader((base/'mordell.ndjson.zst').open('rb')),4194304)
    vals=open(base/'expr.bin','wb',buffering=1<<24)
    other=open(base/'index.jsonl','wb',buffering=1<<22)
    streams=open(base/'lits.jsonl','wb',buffering=1<<21)
    # Each record is five unsigned 32-bit little-endian words.
    put=struct.Struct('<5I').pack
    idx=0
    binders={'default':0,'implicit':1,'strictImplicit':2,'instImplicit':3}
    lit=0
    for line in stream:
        o=j.loads(line)
        if 'ie' not in o:
            other.write(line)
            continue
        assert o['ie']==idx
        idx+=1
        if 'app' in o:
            v=o['app']; row=put(1,v['fn'],v['arg'],0,0)
        elif 'const' in o:
            v=o['const']; row=put(2,v['name'],lit,0,0); lit+=1; streams.write(j.dumps(v['us'])+b'\n')
        elif 'bvar' in o: row=put(3,o['bvar'],0,0,0)
        elif 'sort' in o: row=put(4,o['sort'],0,0,0)
        elif 'lam' in o:
            v=o['lam']; row=put(5,v['type'],v['body'],v['name'],binders[v['binderInfo']])
        elif 'forallE' in o:
            v=o['forallE']; row=put(6,v['type'],v['body'],v['name'],binders[v['binderInfo']])
        elif 'letE' in o:
            v=o['letE']; row=put(7+int(v['nondep']),v['type'],v['value'],v['body'],v['name'])
        elif 'proj' in o:
            v=o['proj']; row=put(9,v['struct'],v['typeName'],v['idx'],0)
        elif 'natVal' in o or 'strVal' in o:
            row=put(10 if 'natVal' in o else 11,lit,0,0,0)
            lit+=1; streams.write(j.dumps(o.get('natVal',o.get('strVal')))+b'\n')
        else:raise ValueError(o)
        vals.write(row)
        if idx%10000000==0: print(idx,flush=True)
    for f in vals,other,streams:f.close()
    print('Complete',idx,lit,flush=True)
if __name__=='__main__':run()
