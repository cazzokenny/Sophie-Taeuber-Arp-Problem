"""Compare complete sets of disk descriptions, preserving cyclic faces.
Usage: python3 compare.py directory. The directory contains kk.txt and kk.log
for each order and each rim length, as written by Driver.lean.
"""
import json,hashlib,sys
from pathlib import Path
from runpy import run_path
here=Path(__file__).resolve().parent
source=here.parent/'audit/original504/disks.py'
reference=run_path(str(source))
def check(a,msg):
    if not a:raise ValueError(msg)
def rotate(f):
    j=f.index(min(f))
    return f[j:]+f[:j]
def diagnose(words,k,r):
    dom=set(range(k))
    side={(i,(i+1)%r) for i in range(r)}
    seen=set()
    for f in words:
        check(3<=len(f)<=6 and len(set(f))==len(f),'face size or repetition')
        check(set(f)<=dom,'numbering outside the vertex range')
        for e in zip(f,f[1:]+f[:1]):
            check(e not in seen,'repeated directed edge')
            seen.add(e)
    check({(i,j) for i,j in seen if (j,i) not in seen}==side,'incorrect exterior')
    check(all(sum(i in f for f in words)>=4 for i in range(r,k)),'degree test')
    check(sum(len(f)-2 for f in words)==2*k-r-2,'Euler relation')
def compare(k,r,folder):
    report=folder/f'{k}{r}.log'
    n,b,raw,passed,written=map(int,report.read_text().split())
    check((k,r)==(n,b),'header')
    tri=reference['tri'](r,k-r)
    check(raw==len(tri) and passed==sum(reference['simple'](r,k,t) for t in tri),'triangular census')
    raw_set=set()
    lines=0
    with open(folder/f'{k}{r}.txt') as fh:
        for line in fh:
            words=tuple(tuple(f) for f in json.loads(line))
            diagnose(words,k,r)
            raw_set.add(tuple(sorted(rotate(f) for f in words)))
            lines+=1
    check(lines==written,'line count')
    got={reference['canonical'](r,t) for t in raw_set}
    expected=list(reference['generate'](k,r))
    check(len(set(expected))==len(expected),'duplicate historical key')
    check(got==set(expected),('set difference',k,r,len(got-set(expected)),len(set(expected)-got)))
    digest=hashlib.sha256(repr(sorted(got)).encode()).hexdigest()
    return (k,r,raw,passed,lines,len(raw_set),len(got),digest)
if __name__=='__main__':
    print('k r triangular degreePass outputs fixedLabels classes SHA256')
    for k in [7,8,9]:
        rows=[compare(k,r,Path(sys.argv[1])) for r in range(4,k+1)]
        for row in rows:print(*row,flush=True)
        print('total',k,*(sum(row[j] for row in rows) for j in range(2,7)),flush=True)
    print('The two complete sets of canonical face words agree for every order and rim size.')
