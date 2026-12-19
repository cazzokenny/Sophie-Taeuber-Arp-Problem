from pathlib import Path
import os, subprocess as sp, tempfile
here=Path(__file__).resolve().parent
src=here/'original504'
env=dict(os.environ)
env.setdefault('OMP_NUM_THREADS','3')
with tempfile.TemporaryDirectory() as tmp:
    def run(*args,**kw):sp.run(args,cwd=tmp,env=env,check=True,**kw)
    run('python3','-B',str(src/'disks.py'),'5','9')
    run(env.get('CXX','g++'),'-std=c++17','-O3','-fopenmp','-I',str(src),str(here/'directions.cpp'),'-o','compare')
    for k in (5,9):
        with open(Path(tmp)/f'disk{k}.txt') as f:run('./compare',stdin=f)
