from cases import *
X=[0,231,28,203,99,132,63,168]
E=[tuple(map(int,s)) for s in "02 04 05 06 13 14 15 17 26 27 36 37 45 46 57 67".split()]
assert len({abs(X[a]-X[b]) for a,b in E})==9
D=lcm(*(abs(X[a]-X[b]) for a,b in E))
n=16
I=[[k for k,e in enumerate(E)if i in e]for i in range(8)]
C=[[D//(X[i]-X[sum(E[k])-i]) for k in I[i]]for i in range(8)]
assert [sum(t) for t in C]==[-16*D//231,16*D//231]+[0]*6
tot=Counter()
for j in range(1,1<<16):
 if sum(sum(c for c,k in zip(w,K) if (j>>k)&1)!=0 for w,K in zip(C,I))==2:tot[j.bit_count()]+=1
print('All nonempty subsets checked, exactly two imbalances by size',tot,'common scale',D)
assert tot=={1:16,16:1}
z='''import Std
namespace Exact16
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
def bit (b : Bool) : Int := if b then 1 else 0
'''
var=['b'+str(i) for i in range(16)]
def args(L):return ' '.join(var[i]for i in L)
def eqs(L,s):return ' ∧ '.join(var[i]+' = '+s for i in L)
z+='def common : Int := '+str(D)+'\n'
z+='theorem scale :\n    '+' ∧\n    '.join(f'({x} - ({y} : Int)) * ({c}) = common' for x,y,c in [(X[i],X[sum(E[k])-i],c) for i in range(8) for k,c in zip(I[i],C[i])])+' := by decide +kernel\n'
for i,(L,w) in enumerate(zip(I,C)):
 v=args(L)
 z+=f'def f{i} ({v} : Bool) : Int := '+' + '.join(f'({c})*bit {var[j]}'for c,j in zip(w,L))+'\n'
 val='false' if i<2 else var[L[0]]
 z+=f'theorem law{i} : ∀ {v} : Bool, f{i} {v} = 0 → '+eqs(L if i<2 else L[1:],val)+' := by decide +kernel\n'
z+='theorem currents : '+' ∧\n    '.join('f%d '%i+' '.join('true'for _ in I[i])+f' = {sum(C[i])}'for i in range(8))+' := by decide +kernel\n'
z+='#print axioms scale\n#print axioms currents\n'
for i,j in combinations(range(8),2):
 h=[k for k in range(8)if k not in (i,j)]
 cols=[k for k in range(16)if E[k]!=(i,j)]
 z+=f'theorem poles{i}{j} ({args(cols)} : Bool)\n    '+'\n    '.join(f'(h{k} : f{k} {args(I[k])} = 0)' for k in h)+' :\n    '
 z+=eqs(cols,'false' if (i,j)!=(0,1)else 'b0')+' := by\n'
 for k in h:z+=f'  have r{k} := law{k} {args(I[k])} h{k}\n'
 z+=f'  grind\n#print axioms poles{i}{j}\n'
z+='end Exact16\n'
(poly/'Network.lean').write_text(z)
