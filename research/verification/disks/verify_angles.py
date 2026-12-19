"""Run both engines and compare the full sorted direction and gap tables per disk."""
from pathlib import Path
import subprocess as sp
import hashlib,os,sys,tempfile
from concurrent.futures import ThreadPoolExecutor, as_completed
from collections import defaultdict

def insist(b,why):
    if not b: raise ValueError(why)

def test(job):
    k,serial,line=job
    r=int(line.split()[1])
    with tempfile.TemporaryDirectory(dir=root) as folder:
        def call(tool, *args, data=None):
            return sp.run([root/tool,*args],cwd=folder,input=data,stdout=sp.PIPE,check=True).stdout
        def read(name):
            return (Path(folder)/name).read_bytes()
        call("before","words","cpp",data=line)
        call("after","again","quotient",data=line)
        insist(read("words")==read("again"),("order",k,serial))
        kept=int(read("quotient"))
        raw=int(call("fast","words","lean"))
        one=read("cpp").splitlines()
        two=read("lean").splitlines()
        insist(raw==int(one[0])==int(two[0])==len(one)-1==len(two)-1,("count",k,serial))
        size=2*sum(map(len,read("words").split()[2:]))
        del one[0],two[0]
        one.sort()
        two.sort()
        insist(one==two,("mismatch",k,serial))
        insist(0<=kept<=raw and (kept>0)==(raw>0),("quotient",k,serial))
        h=hashlib.sha256(read("words"))
        last=None
        for rec in two:
            insist(len(rec)==size and rec!=last,("length or duplicate",k,serial))
            h.update(rec)
            last=rec
        return k,serial,r,raw,kept,h.hexdigest()

if __name__=="__main__":
    root=Path(sys.argv[1]).resolve()
    jobs=[(k,i,line) for k in (7,8,9) for i,line in enumerate((root/f"disk{k}.txt").read_bytes().splitlines(keepends=True))]
    out=[]
    with ThreadPoolExecutor(max_workers=int(os.environ.get("ANGLE_JOBS","4"))) as pool:
        future=[pool.submit(test,j) for j in jobs]
        for n,j in enumerate(as_completed(future),1):
            rec=j.result()
            out.append(rec)
            if n%50==0 or n==len(jobs):
                print(n,len(jobs),sum(row[3] for row in out),file=sys.stderr,flush=True)
    groups=defaultdict(list)
    for rec in sorted(out):groups[rec[0],rec[2]].append(rec)
    print("k r disks fullTables cppOrbits SHA256")
    for k in (7,8,9):
        total=[0,0,0]
        for r in range(4,k+1):
            rows=groups[k,r]
            amounts=[len(rows),sum(row[3] for row in rows),sum(row[4] for row in rows)]
            total=[a+b for a,b in zip(total,amounts)]
            digest=hashlib.sha256("".join(row[5] for row in rows).encode()).hexdigest()
            print(k,r,*amounts,digest)
        print("total",k,*total)
    print("All sorted tables of cyclic gap and direction words agree before symmetry reduction.")
