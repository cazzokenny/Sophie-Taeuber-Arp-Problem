"""Inject the second arithmetic reader into a temporary source copy only."""
from pathlib import Path
import os, subprocess as sp, tempfile, shutil
here=Path(__file__).resolve().parent
original=here/'original504'
with tempfile.TemporaryDirectory() as tmp:
    t=Path(tmp)
    for path in original.iterdir():
        if path.is_file():shutil.copy2(path,t/path.name)
    shutil.copy2(here/'second504.hpp',t)
    def edit(f,old,new):
        path=t/f
        text=path.read_text()
        assert text.count(old)==1,old
        path.write_text(text.replace(old,new))
    def insert(old,new):
        edit('solve.hpp',old,old+'\n        '+new)
    insert('vector<Pt> grid;','#include "second504.hpp"')
    insert('Wide sum;', 'Shadow reader;')
    insert('W mult=W(h+0.5L);','reader.record(row[id],mult);')
    edit('solve.hpp','return sum.constant()<0;',
        'if(sum.constant()>=0)return false; assert(reader.corner()<0);return true;')
    insert('tangent[i]=p*U-unit(D)*b;', 'twice(h,B[i],U,b,weight[i],tangent[i]);')
    insert('int denom=3;bool all=true;', 'int trial=3;')
    insert('Wide pos,neg;', 'Shadow lcheck,rcheck;')
    insert('neg.add(tangent[i],llround(w*(hi-t[i])));',
        'lcheck.record(tangent[i],llround(w*(t[i]-lo)));rcheck.record(tangent[i],llround(w*(hi-t[i])));')
    insert('int s=pos.limit(j,1),e=neg.limit(j,-1);','lcheck.check(j,1,s);rcheck.check(j,-1,e);')
    insert('value[j]=grid[s];denom=lcm(denom,grid[s].second);',
        '''int old=trial;
              while(trial<=LIMIT && trial%value[j].second)trial+=old;
              assert((trial==denom) || (denom>LIMIT && trial>LIMIT));''')
    edit('enumerate.cpp','init_grid();','init_grid();verifyGrid();')
    env=dict(os.environ)
    env.setdefault('OMP_NUM_THREADS','3')
    def run(*args,**kw):
        sp.run(args,env=env,cwd=t,check=True,**kw)
    run('python3','-B','disks.py','5','9')
    run(env.get('CXX','g++'),'-std=c++17','-O3','-fopenmp','-ftrapv',
        'enumerate.cpp','-o','checked')
    for k in [5,9]:
        output=t/f'fixed{k}.txt'
        with open(t/f'disk{k}.txt') as f,open(output,'w') as g:
            run('./checked',str(k),stdin=f,stdout=g)
        assert output.read_bytes()==(b'' if k==5 else (t/'candidates.txt').read_bytes())
        print('Second arithmetic check passed at order',k,flush=True)
