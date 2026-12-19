import Plus.Ring65Port
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

def Apart (v : V) (i : D) (w x : V) (j : D) (y : V) :=
  ∀u,toward v i u → toward u i w → toward x j u → toward u j y → False

theorem midLink (l : (v=e.a ∧ i=e.dir ∧ w=e.b) ∨ (v=e.b ∧ i=rev e.dir ∧ w=e.a))
    (h : toward v i u) (k : toward u i w) : e.mid u := by
  rcases l with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨h,k⟩
  have t := backward h;have b := backward k
  rw [flipDir] at t b;exact ⟨b,t⟩

theorem apartOf (g : Placed p c) (a : c.link v i w) (b : c.link x j y)
    (l : v≠x) (k : v≠y) : Apart v i w x j y := by
  obtain ⟨e,m,u⟩ := a;obtain ⟨r,n,h⟩ := b
  intro z i' j' x' y'
  have := g.separate _ m _ n _ r.dir (midLink u i' j') (.inr ⟨midLink h x' y',.inl rfl⟩)
  subst r;grind

structure Ground (s : Int) (k : Nat) (F : Gates) : Prop where
  meter : Meter s k F
  chord : ¬HasChord s F
  fork : NoFullY s F

structure Frame (s : Int) (k : Nat) (F : Gates) (v w x y : V) (i j d f : D) : Prop where
  land : Ground s k F
  a : Deep (hex s) v
  b : Deep (hex s) w
  c : Deep (hex s) x
  z : Deep (hex s) y
  ab : Wall F v i w
  bc : Wall F w j x
  cz : Wall F x d y
  za : Wall F y f v
  pa : Port F v f i
  pb : Port F w i j
  pc : Port F x j d
  pz : Port F y d f
  ac : Apart v i w x d y
  bz : Apart w j x y f v

def Rows (s : Int) (k : Nat) (i j d f : D) := ∃F v w x y,Frame s k F v w x y i j d f

theorem frameOf (a : Atlas (hex s) ps cs) (m : c∈cs)
    (g : Ground s k (gate ps)) (t : NoTriangle c) (r : Cycle4 c) :
    ∃i j d f,Rows s k i j d f := by
  obtain ⟨v,w,y,x,h,⟨i,ab⟩,l,r,⟨d,cz⟩,ac,bz,sa,sb,sc,sz⟩ := r
  obtain ⟨j,bc⟩ := Graph.mirror r
  obtain ⟨f,za⟩ := Graph.mirror l
  have pl := a.placed _ m
  have ma : v∈c.nodes := h.mem_iff.mpr (by simp)
  have mb : w∈c.nodes := h.mem_iff.mpr (by simp)
  have mc : x∈c.nodes := h.mem_iff.mpr (by simp)
  have mz : y∈c.nodes := h.mem_iff.mpr (by simp)
  have mem (u : V) (o : u∈c.nodes) : u=v ∨ u=w ∨ u=x ∨ u=y := by
    have := h.mem_iff.mp o
    simp only [List.mem_cons,List.not_mem_nil,or_false] at this;grind
  have nz := h.nodup_iff.mp pl.nv
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at nz
  have na : v≠x := by grind
  have nb : w≠y := by grind
  refine ⟨i,j,d,f,gate ps,v,w,x,y,g,pl.core _ ma,pl.core _ mb,pl.core _ mc,pl.core _ mz,
    linkWall a m ab,linkWall a m bc,linkWall a m cz,linkWall a m za,?_,?_,?_,?_,
    apartOf pl ab cz na (by grind),apartOf pl bc za nb (by grind)⟩
  · exact portOf a m t (by intro u o;have := mem _ o;grind) mz mb mc (Ne.symm nb)
      na ac sa za ab ⟨_,bc⟩ ⟨_,cz⟩ ma
  · exact portOf a m t mem ma mc mz na nb bz sb ab bc ⟨_,cz⟩ ⟨_,za⟩ mb
  · exact portOf a m t (by intro u o;have := mem _ o;grind) mb mz ma nb (Ne.symm na)
      (fun l => ac (Graph.mirror l)) sc bc cz ⟨_,za⟩ ⟨_,ab⟩ mc
  exact portOf a m t (by intro u o;have := mem _ o;grind) mc ma mb (Ne.symm na)
      (Ne.symm nb) (fun l => bz (Graph.mirror l)) sz cz za ⟨_,ab⟩ ⟨_,bc⟩ mz

open Narrow04 in
theorem coarseRows (u : Index k) (g : Dissection s k ps)
    (b : Division (hex s) qs) (j : Joins ps qs) (l : 2≤qs.length) (h : qs.length≤5) :
    ∃i j d f,Rows s k i j d f := by
  obtain ⟨_,c,a,t⟩ := Weave.unframed u g b j l h
  have m : c∈[c] := List.mem_cons_self
  exact frameOf a m ⟨measuring b g.side (joinsPaid (Join20.equalOfPerfect g) b j l),
    Weave.noCoarseChord u g j,inheritsY j (clean u g).2⟩ (regular u g a j l m).2 t
#print axioms coarseRows

end Ring65
