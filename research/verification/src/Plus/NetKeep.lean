import Plus.NetGraph
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

/-- Components are given as a partition of the actual unit interfaces, with
    no shared sites in the open parent. Shared boundary endpoints are allowed. -/
structure Atlas (p : Box) (ps : List Box) (cs : List Graph) : Prop extends Division p ps where
  distinct : cs.Nodup
  placed : ∀c∈cs,Placed p c
  trace : ∀v d,cuts p ps v d ↔ ∃c∈cs,c.wall v d
  uniqueRay : ∀c∈cs,∀b∈cs,∀v d,c.wall v d → b.wall v d → c=b
  uniqueSite : ∀c∈cs,∀b∈cs,∀v,Deep p v → ∀d i,c.wall v d → b.wall v i → c=b

variable {ps : List Box} {cs : List Graph} {c : Graph}
def opened (p : Box) (c : Graph) : Gates := fun v d => both p v d ∧ ¬c.wall v d
theorem Atlas.part (a : Atlas p ps cs) (m : c∈cs) (f : c.wall v d) : cuts p ps v d :=
  (a.trace v d).mpr ⟨_,m,f⟩
theorem Atlas.whole (a : Atlas p ps cs) (m : c∈cs) (k : Deep p v) (h : c.wall v d)
    (i : D) (l : cuts p ps v i) : c.wall v i := by
  obtain ⟨b,n,s⟩ := (a.trace _ _).mp l
  have := a.uniqueSite _ m _ n _ k _ _ h s
  subst b;exact s
theorem Atlas.loc (a : Atlas p ps cs) (m : c∈cs) : Local (opened p c) := by
  constructor
  · rintro v d ⟨k,f⟩
    constructor
    · rw [both,(atOther v d).1,(atOther v d).2];exact k.symm
    intro h
    have u := (a.placed _ m).symm h
    rw [flipDir,show step (step v d) (rev d)=v by cases d <;> simp [step,rev]] at u
    exact f u
  rintro v d x y z i
  have t := deep3 x.1 y.1 z.1
  refine ⟨allGates t i,fun h => ?_⟩
  have r (j : D) (k : opened p c v j) : gate ps v j :=
    Classical.byContradiction (fun g => k.2 (a.whole m t h j ⟨k.1,g⟩))
  exact (a.part m h).2 (a.toDivision.localGate.fill v d (r _ x) (r _ y) (r _ z) i)
theorem Atlas.retain (a : Atlas p ps cs) (m : c∈cs) :
    ∃qs,Division p qs ∧ Joins ps qs ∧ cuts p qs=c.wall := by
  obtain ⟨qs,g,r,t⟩ := coarsen a.toDivision (a.loc m) (fun _ _ x => x.1)
    (fun _ _ x => ⟨a.toDivision.cap x,fun k => (a.part m k).2 x⟩)
  refine ⟨qs,g,r,?_⟩
  funext v d;apply propext
  unfold cuts;rw [t];unfold opened
  have : c.wall v d → both p v d := fun h => (a.part m h).1
  grind

theorem Atlas.angular (a : Atlas p ps cs) (m : c∈cs) (n : v∈c.nodes) :
    star (c.wall v) := by
  have t := (a.placed _ m).core _ n
  obtain ⟨i,_,_,w,_⟩ := (a.placed _ m).reduced _ n
  have b (d : D) : c.wall v d ∨ c.wall v (nxt d) ∨ c.wall v (nxt (nxt d)) := by
    apply Classical.byContradiction;intro u
    exact ((a.loc m).fill v d ⟨allGates t _,fun h => u (.inl h)⟩
      ⟨allGates t _,fun h => u (.inr (.inl h))⟩
      ⟨allGates t _,fun h => u (.inr (.inr h))⟩ i).2 w
  have f := b E;have g := b N;have h := b L
  have i := b W;have j := b S;have k := b R
  simp only [nxt] at f g h i j k;unfold star;grind

theorem Atlas.splitFlux (a : Atlas p ps cs) (v : V) :
    flux p (cuts p ps) v=tot cs (fun c => flux p c.wall v) := by
  have r (d : D) : tot cs (fun c => tag (c.wall v d))=tag (cuts p ps v d) := by
    rw [once a.distinct _ (fun _ m _ n => a.uniqueRay _ m _ n _ _),a.trace]
  have k : tot cs (fun c => tag (active p c.wall v))=tag (active p (cuts p ps) v) := by
    rw [once a.distinct _ (by
      rintro b m c n ⟨h,i,f⟩ ⟨_,j,g⟩;exact a.uniqueSite _ m _ n _ h _ _ f g)]
    apply congrArg tag;apply propext
    constructor
    · rintro ⟨_,m,h,d,f⟩;exact ⟨h,d,a.part m f⟩
    rintro ⟨h,d,f⟩;obtain ⟨_,m,g⟩ := (a.trace _ _).mp f
    exact ⟨_,m,h,d,g⟩
  unfold flux;rw [subTot,addTot,addTot,r,r,r,k]

end Net45
