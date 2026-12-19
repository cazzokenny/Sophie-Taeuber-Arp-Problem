"""Test both reduced arithmetic banks against all compiled disk tickets.
Run after algebra/replay.py in the same temporary directory."""
from pathlib import Path
import sys,subprocess,lzma,re,hashlib
if not __debug__:raise SystemExit('Run Python without optimization')
z=Path(__file__).resolve().parent
d=z.parent/'blocks'
a=d.parent/'algebra'
lin=d.parent/'linear'
cover=d.parent/'cover'
root=Path(sys.argv[1]).resolve()
program=root/'bin/RunDisk'
def getmask(module):
    text=((d if module in ['SmallSystems','FiveSeven'] else z)/(module+'.lean')).read_text()
    return int(re.search(r'^def mask : Nat := (0x[0-9a-f]+)$',text,re.M)[1],16)
def base(k):
    if k==8:return getmask('LatestRows')
    u=(d/'UnaryEntries.lean').read_text()
    return getmask('ClosedRows')|getmask('SmallSystems')|getmask('FiveSeven')|int(re.search(r'Certified records 1005 (0x[0-9a-f]+)',u)[1],16)
def sig(t):return hashlib.sha256(t).hexdigest()
def test(k):
    saved=base(k)
    other=0 if k==7 else getmask('Remaining8')
    assert not saved&other
    count=changed=spare=0
    file=root/f'compact{k}.txt'
    with lzma.open(a/'systems.xz','rt') as rows,file.open('w') as out:
        for i,line in enumerate(rows):
            label,kind,p=line.rstrip().split(' ',2)
            if (saved>>i)&1:
                count+=1
                if kind=='mat':
                    m,n,q,j,s,r,*rest=map(int,p.split())
                    assert q==0 and j==m-1
                    p=' '.join(map(str,[m,n,0,j,0,0]+rest[:m+n*(m+1)*(m+2)//2]))
                    changed+=1
            elif (other>>i)&1:spare+=1
            else:
                # Empty geometry for a slot never requested by these traces.
                # The separate trace pass checks that no leaf uses such a slot.
                p='0 0 0 0 0 0'
            print(label,kind,p,file=out)
    assert count==saved.bit_count() and spare==other.bit_count()
    print(k,'stored',count,'payloads removed',changed,'external',spare,'stream',sig(file.read_bytes()),flush=True)
    args=[program,file,lin/'all8.txt',lin/f'all{k}.txt',a/'fixed.txt',cover/f'sym{k}.txt',
          root/f'hints{k}',root/f'route{k}']
    result=subprocess.run(args,capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stderr.decode(errors='replace')[:1000])
    rows=[s for s in (a/'disks.log').read_bytes().splitlines(True) if s.startswith(f'PASS {k} '.encode())]
    assert b''.join(rows)==result.stdout
    print(k,len(rows),'disks',sum(int(s.split()[4]) for s in rows),'tables',sig(result.stdout),flush=True)
    file.unlink()
if __name__=='__main__':
    tests=[int(x) for x in sys.argv[2:]] or [7,8]
    for k in tests:test(k)
    if tests==[7,8]:print('PASS 198 complete disk blocks with the updated arithmetic databases.')
