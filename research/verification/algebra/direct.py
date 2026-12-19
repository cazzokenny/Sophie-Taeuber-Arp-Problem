"""Regenerate the linear part in Lean traversal order on exactly the
shortened lists. Match by the gap and direction digits at every position."""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import tempfile,subprocess,sys,gzip,os
from concurrent.futures import ThreadPoolExecutor
home=Path(__file__).resolve().parent
data=home.parent/'linear';cover=home.parent/'cover'
def order(k):
    words=(data/f'ordered{k}.txt').read_text().splitlines()
    active={int(z.split()[0]) for r in range(4,k+1) for z in (cover/f'keys/{k}{r}.keys').read_text().splitlines()}
    ids=sorted(active & set(range(len(words))))
    names={7:'Seven',8:'Eight'}
    source=(cover/f'Basis{names[k]}.lean').read_text()
    actual=[s.strip().rstrip(',').removesuffix(']') for s in source.splitlines() if s.startswith('  ⟨')]
    def disk(i):
        t,r,*w=words[i].split();ws=[list(map(int,x)) for x in w];a,b=ws[0][:2]
        return f'⟨{r},{t},({a},{b}),{ws[0]},{ws[1:]}⟩'
    lookup={disk(i):i for i in ids}
    assert len(actual)==len(ids)==len(lookup) and set(actual)==set(lookup)
    ids=[lookup[x] for x in actual]
    return ids,words
def work(arg):
    bin,k,group,words=arg
    with tempfile.TemporaryDirectory() as tmp:
        d=Path(tmp);src=d/'disks';angles=d/'angles';proof=d/'proof';res=d/'rest'
        src.write_text(''.join(words[i]+'\n' for i in group))
        def run(name,*args):
            return subprocess.run([bin/name,*args],stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True,check=True).stdout
        n=int(run('fast',src,angles))
        run('suggest',src,angles,proof)
        if len(sys.argv)>2:
            out=Path(sys.argv[2])/f'proof{k}_{group[0]}'
            out.write_bytes(proof.read_bytes())
        results=run('Stream',src,angles,proof,res)
        counts=[list(map(int,x.split())) for x in results.splitlines()]
        assert len(counts)==len(group)
        remaining=[[] for _ in group]
        for s in res.read_text().splitlines():
            i,t,c=s.split();remaining[int(i)].append((int(t),c))
        with angles.open() as f:
            for j,i in enumerate(group):
                c=counts[j];a=int(f.readline());r=int(words[i].split()[1])
                assert c[:4]==[j,k,r,a] and c[4]+len(remaining[j])==a and c[7]==len(remaining[j])
                left={b for b,_ in remaining[j]}
                strings=[f.readline().strip() for _ in range(a)]
                assert all(strings) and len(set(strings))==a
                assert [(b,v) for b,v in enumerate(strings) if b in left]==remaining[j]
            assert not f.read()
        assert n==sum(c[3] for c in counts)
        return [(i,c[3],c[4],m) for i,c,m in zip(group,counts,remaining,strict=True)]
def check(bin,k):
    ids,words=order(k)
    original={i:{} for i in ids}
    for z in gzip.open(data/f'left{k}.txt.gz','rt'):
        i,b,c=z.split();i=int(i)
        if i in original:
            assert c not in original[i]
            original[i][c]=int(b)
    sym={(int(a),c) for a,b,c,*_ in map(str.split,(cover/f'sym{k}.txt').read_text().splitlines())}
    counts=(data/f'counts{k}.txt').read_text().splitlines()
    jobs=[(bin,k,ids[i:i+4],words) for i in range(0,len(ids),4)]
    with ThreadPoolExecutor(max_workers=int(os.getenv('DIRECT_JOBS',2))) as pool:
        results=[w for batch in pool.map(work,jobs) for w in batch]
    assert [j[0] for j in results]==ids
    rows=[];alln=direct=moved=same=0
    for i,n,d,L in results:
        assert list(map(int,counts[i].split()[3:5]))==[n,d]
        assert {c for _,c in L}==set(original[i])
        alln+=n;direct+=d
        for t,c in L:
            old=original[i][c];same+=int(t==old)
            moved+=int((i,c) in sym)
            rows.append(f'{i} {old} {t} {c}\n')
    out=''.join(rows).encode()
    print(k,len(ids),alln,direct,len(rows),moved,len(rows)-moved,same,sha256(out).hexdigest(),flush=True)
    if len(sys.argv)>2:
        folder=Path(sys.argv[2])
        (folder/f'orders{k}').write_bytes(out)
        with (folder/f'hints{k}').open('wb') as f:
            for i in ids[::4]:
                src=folder/f'proof{k}_{i}'
                f.write(src.read_bytes())
                src.unlink()
if __name__=='__main__':
    print('k disks tables linear residual sym after-sym same-ordinal sha256')
    for k in (7,8):check(Path(sys.argv[1]).resolve(),k)
