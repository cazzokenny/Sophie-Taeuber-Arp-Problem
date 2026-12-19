"""Run the compiled checkers or read their raw output in an existing work directory."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import lzma,sys,os,subprocess
from direct import data,home,cover
if not __debug__:raise SystemExit('Use python without -O')
root=Path(sys.argv[1]).resolve()
bin=root/'bin'
again='--collected' not in sys.argv
def show(tag,rows):
    print(tag,len(rows),sha256((''.join(s+'\n' for s in rows)).encode()).hexdigest(),flush=True)
def run(name,out,*args):
    with (root/out).open('w') as f:subprocess.run([bin/name,*args],stdout=f,check=True)
def systems():
    buf=lzma.open(home/'systems.xz','rb').read()
    m=root/'accepted.data'
    if again:m.write_bytes(buf)
    assert m.read_bytes()==buf
    lines=buf.decode().splitlines()
    names=sorted('PASS '+' '.join(x.split(' ',2)[:2]) for x in lines)
    assert len(names)==len(set(names))==16597
    def part(i):
        z=root/f'all97_{i:02d}'
        if again:
            z.write_text(''.join(l+'\n' for l in lines[i::4]))
            run('RunSystems',z.name+'.out',z)
        return z.with_suffix('.out').read_text().splitlines()
    with ThreadPoolExecutor(max_workers=int(os.getenv('AREA_JOBS',4))) as pool:
        result=sorted(v for c in pool.map(part,range(4)) for v in c)
    assert result==names
    show('systems',result)
    bad=home/'bad.txt'
    p=subprocess.run([bin/'RunSystems',bad],capture_output=True,text=True)
    out=p.stdout.splitlines()
    assert p.returncode!=0 and 'Failures 6, checked 0' in p.stderr
    assert out==['FAIL '+' '.join(s.split(' ',2)[:2]) for s in bad.read_text().splitlines()]
    show('negative-controls',out)
    return m

m=systems()
disks=[]
for k in (7,8):
    assert (root/f'orders{k}').read_bytes()==lzma.open(home/f'order{k}.xz','rb').read()
    f=home/f'traces{k}.xz'
    if again:
        path=root/f'traces{k}'
        path.write_bytes(lzma.open(f,'rb').read())
        run('RunCharts',f'link{k}',m,data/f'ordered{k}.txt',path)
        path.unlink()
        run('RunDisk',f'done{k}',m,data/'all8.txt',data/f'all{k}.txt',home/'fixed.txt',
            cover/f'sym{k}.txt',root/f'hints{k}',root/f'route{k}')
    labels=(root/f'link{k}').read_text().splitlines()
    with lzma.open(f,'rt') as inp:
        assert labels==[' '.join(l.split(' ',6)[:6]) for l in inp]
    assert len(set(labels))==len(labels)
    show(f'links-{k}',labels)
    blocks=(root/f'done{k}').read_text().splitlines()
    assert len(blocks)=={7:18,8:180}[k]
    disks.extend(blocks)
assert disks==(home/'disks.log').read_text().splitlines()
assert [sum(int(l.split()[i]) for l in disks) for i in range(4,8)]==[525819,485050,384,40385]
show('disk-blocks',disks)
print('PASS 16597 systems, six negative controls, 40385 charts, 198 disks, 525819 tables.')
