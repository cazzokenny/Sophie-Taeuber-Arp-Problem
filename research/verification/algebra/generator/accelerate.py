"""Replay every exact polynomial certificate. Input comes from check_maps.py."""
from pathlib import Path
import gzip, json, subprocess, tempfile, os
from collections import Counter
from argparse import ArgumentParser

ROOT=Path(__file__).resolve().parent

def require(t,msg):
    if not t:raise ArithmeticError(msg)

def lex(job):
    """Exhaust the rational roots for the 22 systems with a positivity witness."""
    import sympy as s
    name,n,coeff,strict,weak=job
    X=s.symbols('x0:'+str(n))
    Y=X+(s.Integer(1),)
    mon=[a*Y[j] for i,a in enumerate(Y) for j in range(i,n+1)]
    P=[sum(q*t for q,t in zip(f,mon,strict=True)) for f in coeff]
    # Direct lexicographic basis after an exact change of order.
    G=s.groebner(P,*X,domain=s.QQ,order='grevlex')
    if s.S.One in G:return 0
    require(G.is_zero_dimensional,name)
    L=list(G.fglm(order='lex'))
    def visit(k,d):
        if any(f.free_symbols<=d.keys() and f.subs(d)!=0 for f in L):return 0
        if k==0:
            require(all(f.subs(d)==0 for f in P),name)
            u=[d[x] for x in X]+[s.Integer(1)]
            def value(a):return sum(i*j for i,j in zip(a,u,strict=True))
            require(min(map(value,strict))<=0 or min(map(value,weak))<0,
                    ('unresolved',name,u))
            return 1
        v=X[k-1]
        for f in reversed(L):
            if f.free_symbols<=d.keys()|{v}:
                z=f.subs(d)
                if z==0:continue
                if not z.has(v):return 0
                fac=s.Poly(z,v,domain=s.QQ).factor_list()[1]
                return sum(visit(k-1,{**d,v:-q.nth(0)/q.nth(1)})
                           for q,m in fac if q.degree()==1)
        raise ArithmeticError(('missing elimination equation',name,d))
    return visit(n,{})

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
        Path("../accepted").write_text("\n".join(sorted(passed))+"\n")
        require({q.split()[0] for q in passed}==names and len(passed)==len(names),'missing or repeated result')
    print('PASS algebra certificates',len(passed),dict(typ),flush=True)
    if not extra:return
    total=0
    for job in deferred:
        k=lex(job);total+=k
        print('PASS lex',job[0],'rational tuples ruled out',k,flush=True)
    require(total==25,'unexpected root count')
    print('PASS all',len(names),'systems. Lex systems',len(deferred),'rational tuples',total)

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path)
    parser.add_argument('program',type=Path)
    parser.add_argument('-j',type=int,default=4)
    parser.add_argument('--lex',action='store_true',help='also solve all 22 positivity cases via exact lexicographic elimination')
    a=parser.parse_args()
    run(a.directory,a.program,a.j,a.lex)
