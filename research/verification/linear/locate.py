"""Check the numeric provenance of each explicit order-nine statement.

These are executable checks of the disk number and table position, separate
from the kernel proof about the stated table. Run with 'base' or 'mirror'
and the directory of the compiled generators from the census scripts.
"""
from pathlib import Path
from collections import defaultdict,Counter
from tempfile import TemporaryDirectory
from hashlib import sha256
import re,subprocess as sp,sys
from bindings import read,require
home=Path(__file__).resolve().parent
def read_trials(source):
    text=(home/source).read_text()
    entries=re.findall(r'^def test(\d+) : Trial := ⟨(\d+),(\d+),(\d+),\n  (\[\[⟨.*?⟩\]\]),\n ',text,re.M|re.S)
    require(len(entries)==text.count(' : Trial := '),'input rows')
    for j,i,k,r,block in entries:
        groups=block[2:-2].split('],\n  [')
        rows=[[tuple(map(int,v.split(','))) for v in re.findall('⟨([0-9,]+)⟩',g)] for g in groups]
        yield int(j),int(i),int(k),int(r),rows
def main(mode,root):
    mirror=mode=='mirror'
    require(mode in ['base','mirror'],'mode')
    disks=(home/'all9.txt').read_text().splitlines()
    if not mirror:historical=(root/'disk9.txt').read_bytes().splitlines(keepends=True)
    seen=defaultdict(dict)
    joint=Counter()
    ns=0
    for j,i,k,r,rows in read_trials('ExtraIntervals.lean' if mirror else 'IntervalExamples.lean'):
        require(int(disks[i].split()[1])==r and k not in seen[i],'trial reference')
        seen[i][k]=('interval',rows)
        if mirror or j:joint[i]+=1
        ns+=1
    require(ns==(14 if mirror else 24),'number of interval cases')
    for line in (home/('second9.txt' if mirror else 'counts9.txt')).read_text().splitlines():
        t=list(map(int,line.split()[:-1]))
        require(joint[t[1]]==t[7 if mirror else 6],'joint test count')
    nt=0
    for line in (home/('more9.txt' if mirror else 'left9.txt')).read_text().splitlines():
        a,b,c=line.split()
        i=int(a);k=int(b)
        require(k not in seen[i],'repeated table')
        seen[i][k]=('record',read(disks[i],c))
        nt+=1
    require(nt==(18 if mirror else 92),'record matches')
    print('disk table purpose code')
    with TemporaryDirectory() as name:
        p=Path(name);w=p/'words';a=p/'angles'
        for i in sorted(seen):
            if mirror:
                w.write_text(disks[i]+'\n')
                sp.run([root/'fast',w,a],stdout=sp.DEVNULL,check=True)
            else:
                sp.run([root/'before',w,a],input=historical[i],stdout=sp.DEVNULL,check=True)
            require(w.read_text().strip()==disks[i],'ordered disk')
            wanted=seen[i].copy()
            with a.open() as f:
                n=int(next(f))
                for k,line in enumerate(f):
                    if k in wanted:
                        code=line.strip()
                        label,q=wanted.pop(k)
                        require(k<n and read(disks[i],code)==q,'angle reference')
                        print(i,k,label,code)
                    if not wanted:break
            require(not wanted,'table missing')
if __name__=='__main__':main(sys.argv[1],Path(sys.argv[2]).resolve())
