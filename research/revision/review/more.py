from pathlib import Path
from independent import *
from generate import box,q,gen,hdr,dst
def pair(P,Q):
 for k in range(12):
  if image(P,k,True)==image(Q,0,True):return k
 return None
def twin(T):
 for i,j in combinations(range(len(T)),2):
  k=pair(T[i],T[j])
  if k!=None:return i,j,k
 return 0,0,0
def angle(d):
 top,west,sw,bot,right,ne=d
 lines=[(0,1,top),(-1,0,west),(-1,-1,sw),(0,-1,bot),(1,0,right),(1,1,ne)]
 v=set()
 for (a,b,c),(l,m,n) in combinations(lines,2):
  if (r:=a*m-b*l):
   x,y=(c*m-b*n)//r,(a*n-l*c)//r
   if all(i*x+j*y<=k for i,j,k in lines):v.add((x,y))
 return tuple(v)
def cand():
 seen=set(); lines=[];counts=Counter()
 for line in (root/'candidates.txt').read_text().splitlines():
  n,*A=map(int,line.split());T=[angle(A[i:i+6]) for i in range(0,54,6)]
  w=twin(T);counts[n,len(set(map(shape,T)))]+=1
  if w==(0,0,0):seen.add(layout(T))
  raw=[]
  for i in range(0,54,6):
   t,v,l,b,r,h=A[i:i+6];raw.append('⟨'+','.join(map(str,(-v,r,-b,t,-l,h)))+'⟩')
  lines.append('⟨'+str(n)+',['+','.join(raw)+'],'+','.join(map(str,w))+'⟩')
 assert seen==set(layout(json.loads(f.read_text())['cells']) for f in (root/'input').glob('Side*.json'))
 print('Candidates:',sorted(counts.items()))
 return lines
s=hdr.replace('Cells','Congruence')
s+='def candidates : List Candidate := [\n  '+',\n  '.join(cand())+']\n'
s+='''theorem table : candidates.length = 42 ∧ candidates.all screen = true ∧
    (candidates.filter survivor).length = 12 ∧
    (candidates.filter (fun c => c.side < 504)).length = 16 := by decide +kernel
theorem table_bound (c : Candidate) (hc : c ∈ candidates)
    (h : (cl c).Pairwise fun p q => ¬ Cong p q) : c.side = 504 :=
  screen_sound (List.all_eq_true.mp table.2.1 c hc) h
#print axioms table
#print axioms table_bound
end Poly
'''
(dst/'Candidates.lean').write_text(s)
s=hdr.replace('Cells','Congruence')
for f in sorted((root/'input').glob('Local*.json'))+list((root/'input').glob('Gaparm.json')):
 d=json.loads(f.read_text());n=d['name'];k=d['den'];l=d['side'];T=d['cells']
 s+=gen(f)
 (a,b),(c,e),(u,v)=bounds([x for t in T for x in t])
 h=f'⟨{a},{b},{c},{e},{u},{v}⟩'
 print(n,len(T),k, k*(2*(b-a)*(e-c)-(u-a-c)**2-(b+e-v)**2)==len(T)*6*l*l)
 s+=f'''theorem cert{n} : t{n}.length = {len(T)} ∧
    t{n}.all (rowOK {l} {k}) = true ∧
    (t{n}.map Box.spectrum).Nodup ∧ Balanced {h} t{n} := by decide +kernel
#print axioms cert{n}
'''
(dst/'Local.lean').write_text(s+'end Poly\n')
for f in sorted((root/'input').glob('Gap[0-9]*.json')):
 d=json.loads(f.read_text());n=d['name'];k=d['den'];l=d['side'];T=d['cells']
 s=hdr.replace('Cells','Congruence')+gen(f)
 twins=[(i,j,pair(P,T[j])) for i,P in enumerate(T) for j in range(i+1,k) if pair(P,T[j])!=None]
 assert len(twins)==2
 [(a,b,c),(x,y,z)]=twins
 s+=f'''theorem cert{n} : t{n}.length = {k} ∧
    t{n}.all (rowOK {l} {k}) = true ∧
    Balanced (hex {l}) t{n} ∧
    witness t{n} {a} {b} {c} = true ∧ witness t{n} {x} {y} {z} = true ∧
    (((t{n}.eraseIdx {max(b,y)}).eraseIdx {min(b,y)}).map Box.spectrum).Nodup := by
  decide +kernel
#print axioms cert{n}
end Poly
'''
 (dst/(n+'.lean')).write_text(s)
