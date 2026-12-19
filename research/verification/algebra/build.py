"""Compile the executable checker from the same sources as the proofs."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import re,subprocess,sys,os
root=Path(__file__).resolve().parent
project=root.parent/'src'
ir=Path(os.getenv('AREA_IR',str(project/'.lake/build/ir')))
dest=Path(sys.argv[1]).resolve();dest.mkdir(exist_ok=True,parents=True)
os.environ['LEAN_PATH']=str(dest)+':'+os.environ['LEAN_PATH']
todo=[];core=[];seen=set()
def visit(m):
    if m in seen or m in ('Init','Std','Lean'):return
    seen.add(m)
    if m in ('Poly','Plus') or '.' in m:
        c=ir.joinpath(*m.split('.')).with_suffix('.c')
        assert c.exists(),c
        h=c.read_bytes()[:12000].decode('utf-8',errors='ignore').splitlines()[2]
        for dep in re.findall(r'import (\S+)',h):visit(dep)
        core.append((m,c))
    else:
        f=next(p/(m+'.lean') for p in [root,*[root.parent/s for s in ('linear','disks','cover','extension','eight')]] if (p/(m+'.lean')).exists())
        for dep in re.findall(r'^import (\S+)',f.read_text(),re.M):visit(dep)
        todo.append((m,f))
visit(sys.argv[2])
def build(pair):
    m,c=pair
    o=dest/(m+'.o')
    if not o.exists() or c.stat().st_mtime>o.stat().st_mtime:
        # Lake prefixes package initializers. Standalone modules have no Lake package.
        alias=[]
        if m=='FaceCycles' and 'initialize_ResearchEdition_Plus_Work69Final(' in (ir/'Plus/Work69Final.c').read_text():
            alias=['-Dinitialize_Plus_Work69Final=initialize_ResearchEdition_Plus_Work69Final']
        subprocess.run(['leanc','-c',*alias,'-O0' if c.is_relative_to(ir) else '-O3',str(c),'-o',str(o)],check=True)
    return str(o)
with ThreadPoolExecutor(max_workers=int(os.getenv('AREA_JOBS',4))) as pool:
    tasks=[pool.submit(build,q) for q in core]
    for m,f in todo:
        o=dest/(m+'.olean')
        c=dest/(m+'.c')
        if not c.exists() or not o.exists() or f.stat().st_mtime>c.stat().st_mtime:
            print('Compiling',m,flush=True)
            subprocess.run(['lean','-j1','-o',str(o),'-c',str(c),'./'+f.name],cwd=f.parent,check=True)
        tasks.append(pool.submit(build,(m,c)))
    objs=[t.result() for t in tasks]
if todo:subprocess.run(['leanc',*objs,'-o',str(dest/sys.argv[2])],check=True)
