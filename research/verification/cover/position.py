"""Revisit all stored witnesses in both direction traversals."""
from collections import defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
from motions import data,home,unpack
import subprocess,sys

def check(root,fast,history):
    print('k disk sourceOrdinal leanOrdinal action permutation directions')
    for k in (7,8,9):
        lines=(data/f'all{k}.txt').read_text().splitlines()
        historical=(history/f'disk{k}.txt').read_bytes().splitlines(keepends=True)
        requests=defaultdict(dict)
        for line in (home/f'sym{k}.txt').read_text().splitlines():
            a,b,code,j,p=line.split()
            i,t=int(a),int(b)
            if t in requests[i]:raise ValueError('duplicate position')
            requests[i][t]=(code,j,p)
        for i,needed in sorted(requests.items()):
            words=root/'disk'
            angles=root/'angles'
            words.write_text(lines[i]+'\n')
            n=int(subprocess.check_output([fast,words,angles]))
            look={w[0]:[] for w in needed.values()}
            with angles.open() as stream:
                if int(next(stream))!=n:raise ValueError('angle count')
                for t,line in enumerate(stream):
                    if line.strip() in look:look[line.strip()].append(t)
            if i<len(historical):
                subprocess.run([history/'before',words,angles],input=historical[i],stdout=subprocess.DEVNULL,check=True)
                if words.read_text().strip()!=lines[i]:raise ValueError('disk mismatch')
            with angles.open() as stream:
                if int(next(stream))!=n:raise ValueError('angle count changes')
                for t,line in enumerate(stream):
                    if t in needed:
                        code,j,p=needed.pop(t)
                        if t>=n or line.strip()!=code:raise ValueError((k,i,t,'direction mismatch'))
                        if len(look[code])!=1:raise ValueError(('Lean directions',k,i,t))
                        unpack(lines[i],code)
                        print(k,i,t,look[code][0],j,p,code)
                    if not needed:break
                if needed:raise ValueError('missing position')
if __name__=='__main__':
    with TemporaryDirectory() as root:
        check(Path(root),Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
