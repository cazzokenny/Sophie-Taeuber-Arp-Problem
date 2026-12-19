from pathlib import Path as P
import gzip,json,sys
x=P('v97')
u=x/'Minimum-Nine'
hints=json.load(gzip.open(u/'relations.json.gz'))
special=json.loads((u/'positive.json').read_text())
def read(p):
 return {q[0]:list(map(int,q[1:])) for q in map(str.split,(x/p).read_text().splitlines())}
sel=sys.argv[1]
raw=read(sel) if sel!='uni' else {}
uni=read('uni.list')
def entry(job):
    name,n,P,strict,weak=job
    if name in special:
        idx,factors,steps=special[name]
        perm,kind,j=list(range(n)),'pos',0
        row=strict[idx]
        f=[(p,c[::-1]) for p,c in factors]
    else:
        perm,kind,p,steps=hints[name]
        row=[]
        if kind=='uni':
            j,*c=uni[name]
        else:
            j=n-1
            d,*c=raw[name]
            assert len(c)==d+1
        f=[(p,c)]
    t=[name,kind,n,len(P),len(row),j,len(steps)//2,len(f),*perm,*sum(P,[]),*row,*steps]
    for p,ls in f:t.extend([p,len(ls),*ls])
    return ' '.join(map(str,t))
if __name__=='__main__':
    lines={}
    for file in sorted((x/'rows').glob('rows*.jsonl')):
        for s in file.open():
            z=json.loads(s)
            a=z[0]
            if a not in raw and a not in special and a not in uni:continue
            lines[a]=entry(z)
    out=x/(sel+'.data')
    with out.open('w') as f:
        for name in sorted(lines):print(lines[name],file=f)
    print(out,len(lines),out.stat().st_size,flush=True)
