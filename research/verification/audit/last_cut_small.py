"""Compare each cumulative mask in the production scanner against direct roots.
Only the test weights, stopping rule and mask dump change in the temporary binary.
The tested paths include both orientations and the last admissible position.
"""
from tempfile import TemporaryDirectory
from pathlib import Path as P
import subprocess as sp, re
T=P(__file__).resolve().with_name('last_cut.cpp').read_text()
if not __debug__:
    raise SystemExit('Run without -O')
ks=(4,5,6,8,9,12,14,17)
T=T.replace('top = 1692338','top = 17')
T=re.sub(r'(weights\{)[^}]+',r'\1 '+','.join(map(str,ks)),T)
T=T.replace('if (it==1 || it%10==0 || !left)', '''for(auto &a:paths) {
  for(auto c:a.mask) std::cout<<q<<' '<<int(c)<<std::endl;
}
if (it==4) return 0;
if (false)''').replace('if (!left) {','if (false) {')
with TemporaryDirectory() as td:
    tmp=P(td)
    (tmp/"tiny59.cpp").write_text(T)

    sp.run(['g++','-std=c++17','-O2','-ftrapv',str(tmp/'tiny59.cpp'),'-o',str(tmp/'tiny59')],check=True)
    n=0
    for minimum,qs in [(17,[19,23,29,31]),(32,[37,41,43,47]),(68,[71,73,79,83])]:
        raw=sp.check_output([str(tmp/'tiny59'),str(minimum)],text=True)
        out=iter(raw.splitlines()[1:])
        hit={}
        for q in qs:
            for k in ks:
                for m in [k-1,k-2]:
                    for first in [0,1]:
                        for j in range(m-1):
                            a,b=k,1
                            for step in range(j):
                                if step%2==first:a*=m-1-step;b*=m-step
                            D,C=24*a*a,119989756886297*b*b
                            mask=0
                            for h,(Y,r,s) in enumerate([(1,1,1),(1,1,2),(0,1,1),(0,1,2),(0,2,1),(0,2,2)]):
                                vals=[z for z in range(q) if (D*z**(Y+1)*(1-z)-C*((s if Y else r)-(r+s)*z))%q==0]
                                if vals:mask+=1<<h
                                n+=1
                            x=(k,m,first,j)
                            hit[x]=hit.get(x,63)&mask
                            obs=next(out);assert obs==f'{q} {hit[x]}',(x,q,mask,obs,hit[x])
        assert next(out,None) is None
    print(n,'individual residue tests compared with independent exhaustive small-range evaluation')
