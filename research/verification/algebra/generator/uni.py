"""Extract univariate certificates. Input comes from check_maps.py."""
from pathlib import Path
import gzip, json, subprocess, tempfile, os
from collections import Counter
from argparse import ArgumentParser

ROOT=Path(__file__).resolve().parent

def require(t,msg):
    if not t:raise ArithmeticError(msg)

def run(directory,program,workers,extra):
    hints=json.loads(gzip.decompress((ROOT/'relations.json.gz').read_bytes()))
    special=json.loads((ROOT/'positive.json').read_text())
    require(not (set(special)&set(hints)),'duplicate hint')
    names=set(); deferred=[]; typ=Counter()
    with tempfile.TemporaryFile(mode='w+t') as stream:
        for K,rays in [(k,n) for k in range(5,9) for n in range(4,k+1)]:
            for line in open(directory/f'rows{K}_{rays}.jsonl'):
                job=json.loads(line)
                name,n,P,strict,weak=job
                require(name not in names and name.startswith(f'{K}_{rays}_'),'duplicate or invalid label')
                require(len(P)==K-1 and all(len(row)==(n+1)*(n+2)//2 for row in P),'shape')
                names.add(name)
                tail=[]
                if name in special:
                    deferred.append(job)
                    index,factors,pairs=special[name]
                    require(type(index)==int and 0<=index<len(strict),'strict row index')
                    require(len(strict[index])==n+1,'strict row length')
                    perm,kind,p=list(range(n)),'pos',2
                    tail=[*strict[index],len(factors)]
                    for q,poly in factors:tail.extend([q,len(poly)-1,*poly])
                else:
                    perm,kind,p,pairs=hints[name]
                require(len(perm)==n and len(pairs)%2==0,'recipe')
                typ[kind]+=1
                print(name,n,len(P),kind,p,len(pairs)//2,*perm,*sum(P,[]),*pairs,*tail,file=stream)
        require(len(names)==16597 and len(deferred)==22 and (set(hints)|set(special))==names,'coverage')
        stream.seek(0)
        env={**os.environ,'OMP_NUM_THREADS':str(workers)}
        r=subprocess.run([str(program.resolve())],stdin=stream,stdout=subprocess.PIPE,
                         env=env,text=True,check=True)
        passed=r.stdout.splitlines()
        Path("../uni.list").write_text("\n".join(sorted(passed))+"\n")
        expected={s for s,x in hints.items() if x[1]=='uni'}
        require(len(passed)==len(expected)==1005 and {s.split()[0] for s in passed}==expected,'unary records')
    print('PASS unary certificates',len(passed),flush=True)

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path)
    parser.add_argument('program',type=Path)
    parser.add_argument('-j',type=int,default=4)
    a=parser.parse_args()
    run(a.directory,a.program,a.j,False)
