"""Replay the arithmetic screening on every disk from the direction comparison.

Run with a private work directory containing before, suggest, Stream and
diskK.txt. The earlier ordered disk and sorted table digests are checked.
The floating point code can only suggest witnesses. Stream verifies them.
"""
from pathlib import Path
import os, sys, hashlib, subprocess as sp, tempfile
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed

here=Path(__file__).resolve().parent
def check(a,reason):
    if not a:raise ValueError(reason)
def call(tool,*args,data=None):
    sp.run([str(root/tool),*args],input=data,check=True)
def analyze(items):
    k=items[0][0]
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        p=Path(tmp)
        call('before',p/'in',p/'tables',data=b''.join(e[2] for e in items))
        labels=(p/'in').read_bytes().splitlines(keepends=True)
        check(len(labels)==len(items),'shape inputs')
        audits=[]
        with (p/'tables').open('rb') as tb:
            for i,(a,b,c) in enumerate(items):
                r=int(c.split()[1])
                check(list(map(int,labels[i].split()[:2]))==[a,r],'order and rim')
                count=int(tb.readline())
                size=2*sum(map(len,labels[i].split()[2:]))
                strings=sorted(tb.readline().rstrip() for _ in range(count))
                h=hashlib.sha256(labels[i]);last=None
                for text in strings:
                    check(len(text)==size and text!=last,'truncated or duplicate table')
                    last=text;h.update(text)
                audits.append((k,b,r,count,h.hexdigest()))
                del strings
            check(tb.read()==b'','extra angle rows')
        pipe=p/'certificates'
        # A regular temporary file also handles zero-table batches and
        # producers that finish before the checker starts.
        with (p/'progress').open('w') as log:
            sp.run([root/'suggest',p/'in',p/'tables',pipe],stderr=log,check=True)
        with (p/'counts').open('w') as out:
            sp.run([root/'Stream',p/'in',p/'tables',pipe,p/'left'],stdout=out,check=True)
        counts=[list(map(int,t.split())) for t in (p/'counts').read_text().splitlines()]
        check(len(audits)==len(counts),'record totals')
        checked=[]
        for i,((a,b,r,n,h),row) in enumerate(zip(audits,counts)):
            check(row[:4]==[i,a,r,n] and len(row)==9 and sum(row[4:8])==n,'outcome count')
            checked.append((a,b,r,n,*row[4:],h))
        rem=[]
        for line in (p/'left').read_text().splitlines():
            idx,j,code=line.split()
            b=items[int(idx)][1]
            rem.append((k,b,int(j),code))
        check(len(rem)==sum(row[7] for row in checked),'retained count')
        return checked,rem

def jobs(orders):
    x=[]
    for k in orders:
        data=(root/f'disk{k}.txt').read_bytes().splitlines(keepends=True)
        # The orbit counts are used only to distribute work among threads.
        group=[];weight=0
        for b,t in enumerate(data):
            n=(weights[k][b] if k in weights else 1000)
            if group and (weight+n>12000 or len(group)>=20):
                x.append((weight,group));group=[];weight=0
            group.append((k,b,t));weight+=max(n,1)
        if group:x.append((weight,group))
    return [g for _,g in sorted(x,key=lambda z:-z[0])]
def result(orders,checks,rem):
    expected={}
    for row in (here.parent/'disks/angles.log').read_text().splitlines():
        if row[:1] in '789':
            k,r,n,count,old,digest=row.split()
            expected[int(k),int(r)]=(int(n),int(count),digest)
    by=defaultdict(list)
    for row in sorted(checks):
        by[row[0],row[2]].append(row)
    check(len(checks)==len(set(row[:2] for row in checks)),'disk number')
    print('k r disks inputs linear interval joint retained elementary empty nonemptyClosed digest')
    for k in orders:
        total=[0]*9
        for r in range(4,k+1):
            rows=by[k,r]
            digest=hashlib.sha256(''.join(q[-1] for q in rows).encode()).hexdigest()
            a=[len(rows)]+[sum(x[i] for x in rows) for i in range(3,9)]
            a+=[sum(x[3]==0 for x in rows),sum(x[3]>0 and x[7]==0 for x in rows)]
            check((a[0],a[1],digest)==expected[k,r],('input digest',k,r))
            print(k,r,*a,digest)
            total=[a0+b0 for a0,b0 in zip(total,a)]
        print('total',k,*total)
        text=''.join(f'{b} {j} {code}\n' for a,b,j,code in sorted(rem) if a==k)
        (root/f'left{k}.txt').write_text(text)
        print('retained',k,hashlib.sha256(text.encode()).hexdigest())
        (root/f'counts{k}.txt').write_text(''.join(' '.join(map(str,row))+'\n' for row in sorted(checks) if row[0]==k))

if __name__=='__main__':
    root=Path(sys.argv[1]).resolve()
    orders=[int(x) for x in sys.argv[2:]]
    weights={k:list(map(int,(root/f'weight{k}.txt').read_text().split())) for k in orders if (root/f'weight{k}.txt').is_file()}
    checks=[];rem=[];done=0
    todo=jobs(orders)
    with ThreadPoolExecutor(max_workers=int(os.environ.get('SCREEN_JOBS','3'))) as pool:
        tasks=[pool.submit(analyze,g) for g in todo]
        for i,t in enumerate(as_completed(tasks),1):
            a,b=t.result()
            checks.extend(a);rem.extend(b)
            done+=sum(row[3] for row in a)
            if i%10==0 or i==len(todo):print(i,len(todo),len(checks),done,len(rem),file=sys.stderr,flush=True)
    result(orders,checks,rem)
