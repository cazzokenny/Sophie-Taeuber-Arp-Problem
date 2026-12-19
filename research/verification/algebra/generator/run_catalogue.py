"""Regenerate the fourteen catalogues, check linear and comparison certificates,
and write each remaining system with its strict and weak inequalities."""
from geometry import unpack, enum, model, normal, system, verify_linear, require, D
from itertools import product
from pathlib import Path
from collections import Counter
import numpy as np
import gzip,json,sys,time,os
from concurrent.futures import ProcessPoolExecutor

ROOT=Path(__file__).resolve().parent
# Counts are checksums only. Every generated map must pass the stated test.
expected={
    (5,5):(6,2,0,0,4,6),(5,4):(8,1,2,0,5,5),
    (6,6):(115,90,2,0,23,26),(6,5):(401,309,0,0,92,97),(6,4):(160,155,2,0,3,6),
    (7,7):(1903,1790,0,0,113,131),(7,6):(6243,5405,18,0,820,835),
    (7,5):(3082,2731,0,0,351,368),(7,4):(445,445,0,0,0,0),
    (8,4):(6210,6210,0,0,0,0),
    (8,5):(44805,44471,0,2,332,343),
    (8,6):(126531,118771,83,12,7665,7913),
    (8,7):(142083,135967,0,0,6116,6190),
    (8,8):(34213,33599,13,0,601,677)
}

def equality(data,certificate):
    """Equal-area test polygons force a repeated pair by equality in mixed area."""
    scale,L=certificate
    require(type(scale)==int and scale>0 and len(L)==8,'scale')
    J,den,_,B,_,_,_=data
    total=np.zeros(J.shape[-1],dtype=object)
    sig=set()
    for i,row in enumerate(L):
        require(len(row)==6 and all(type(z)==int and z>=0 for z in row),'side vector')
        x=y=s=0
        for (u,v),z in zip(D,row):
            s+=z*(x*v-y*u)
            x+=z*u
            y+=z*v
        require(x==y==0 and 4*s==3*scale**2,'area or closure')
        total+=np.array(row,dtype=object)@B[i]
        sig.add(min(tuple(a[k:]+a[:k]) for a in (row,row[::-1]) for k in range(6)))
    require(not any(total[:-1]) and total[-1]==6*den*scale and len(sig)<8,'comparison')

def halfturn(h,p):
    require(sorted(p)==list(range(len(h))),'vertex permutation')
    for i,r in enumerate(h):
        for d,j in enumerate(r):
            require(h[p[i]][(d+3)%6]==(p[j] if j>=0 else j),'half-turn mismatch')

def process(K,n,catalogue,outdir):
    counts=Counter()
    out=Path(outdir)/f'rows{K}_{n}.jsonl'
    with gzip.open(ROOT/f'geo{K}_{n}.jsonl.gz','rt') as src, open(str(out)+'.tmp','w') as f:
        for index,h in enumerate(catalogue):
            tag,record=json.loads(next(src))
            counts[tag]+=1
            if tag=='half':
                halfturn(h,record)
                continue
            data=model(unpack(h),K)
            if tag=='cut':
                verify_linear(data,K,record)
                continue
            if tag=='equal':
                require(K==8,'wrong area target for equality')
                equality(data,record)
                continue
            J,den,strict,B,walks,rays,arcs=data
            require(tag=='sign' and len(rays)==len(record)==n,'record')
            choices=[]
            for (i,d),(s,proof) in zip(rays,record):
                require(s in (-1,0,1),'sign')
                if s:
                    verify_linear(data,K,proof,-s*(normal(d)@J[i]))
                    choices.append([int(s>0)])
                else:
                    choices.append([0,1])
            for bits in product(*choices):
                P,strict,weak=system(h,K,bits)
                name=f'{K}_{n}_{index}_'+''.join(map(str,bits))
                m=P.shape[1]
                pol=[[int(p[i,j]) for i in range(m) for j in range(i,m)] for p in P]
                line=[name,m-1,pol,strict.tolist(),np.array(weak,dtype=object).tolist()]
                print(json.dumps(line,separators=(',',':')),file=f)
                counts['branches']+=1
        require(src.read()=='','surplus map records')
    values=(len(catalogue),)+tuple(counts[k] for k in ('cut','half','equal','sign','branches'))
    require(values==expected[K,n],(n,'count mismatch',values))
    os.replace(str(out)+'.tmp',out)
    print('PASS pieces',K,'spokes',n,'maps, cut, half, equal, algebra, branches',*values,flush=True)
    return values

def run(K,n,outdir):
    h=enum(K,n)
    with gzip.open(Path(outdir)/f'list{K}{n}.gz','wt') as f:
        for m in h:print(''.join(chr(65+x) for a in m for x in a),file=f)
    return process(K,n,h,outdir)

if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('outdir')
    ap.add_argument('-j',type=int,default=3)
    a=ap.parse_args()
    Path(a.outdir).mkdir(parents=True,exist_ok=True)
    with ProcessPoolExecutor(a.j) as pool:
        jobs=[pool.submit(run,K,n,a.outdir) for K in (8,7,6,5) for n in (7,6,4,5,8) if n<=K]
        rows=[j.result() for j in jobs]
    print('PASS totals',*[sum(col) for col in zip(*rows)])
