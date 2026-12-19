import NoMotion
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
open System75 Transfer76 Rebuild77 Batch79 Rename79 Screening85
namespace Mirror95
set_option maxHeartbeats 3000000
variable {s : Int} {k r i j : Nat} {ps ys : List Box} {c b : Graph} {f h : V → Box}
variable {p q : Box} {v w : V} {vs : List V} {M : V → Word} {d : D}
local notation "flipB" => Trident.backwards

theorem twice (p : Box) : flipB (flipB p)=p := by simp [Trident.backwards]

theorem inj : Function.Injective flipB := by
  intro p q h
  simpa only [twice] using congrArg flipB h

theorem deep (s : Int) (v : V) : Deep (hex s) (rv v) ↔ Deep (hex s) v := by
  simp only [hex,Deep,rv,V.z];omega
theorem touched (p : Box) (v : V) : touch (flipB p) (rv v) ↔ touch p v := by
  simp only [touch,Trident.backwards,rv,V.z];omega
theorem inner (s : Int) (p : Box) : Core s (flipB p) ↔ Core s p := by
  simp only [Core,Trident.backwards];omega

theorem rimCount (a : Data s k ps c f) (u : Data s k (ps.map flipB) b h) :
    c.r=b.r := by
  have v : innerCount s (ps.map flipB)=innerCount s ps := by
    simp only [innerCount,tot,List.map_map,Function.comp_def,inner]
  have := a.ranges.2.2.1
  have := u.ranges.2.2.1
  have := a.boundary.2
  have := u.boundary.2
  omega

theorem reflect (g : Dissection s k ps) : Dissection s k (ps.map flipB) := by
  have u := Trident.reversedGrid (Join20.equalOfPerfect g)
  have y : SameLayout ps (ps.map flipB) := same 0 (List.Perm.refl ps)
  refine ⟨g.side,g.nontrivial,u.count,u.ok,u.cover,?_,ContactOrder.uniqueInFrame g y⟩
  intro p m
  rw [count_area _ (u.ok _ m)]
  have := u.areas _ m
  rw [Int.pow_succ,Int.pow_one] at this
  rw [Int.mul_comm p.area, this,Int.mul_assoc]

theorem follows (v : V) (p q : Box) : Follows (rv v) (flipB p) (flipB q) ↔ Follows v q p := by
  rw [compatible v q p]
  simp only [Follows,Flanks,rightLeft]
  constructor
  · rintro ⟨n,d,y,x⟩
    exact ⟨d,fun e => n (congrArg flipB e.symm),x,y⟩
  rintro ⟨d,n,x,y⟩
  exact ⟨fun e => n (inj e).symm,d,y,x⟩

theorem next (s : Int) (p q : Box) : Next s (flipB p) (flipB q) ↔ Next s q p := by
  have y (p q : Box) : Next s p q ↔ ∃v,¬Deep (hex s) v ∧ Follows v p q := by
    constructor
    · rintro ⟨n,v,d,t,f⟩;exact ⟨v,t,n,d,f⟩
    rintro ⟨v,t,n,d,f⟩;exact ⟨n,v,d,t,f⟩
  rw [y,y]
  constructor
  · rintro ⟨v,t,f⟩
    exact ⟨rv v,fun w => t ((deep _ _).mp w),(follows _ _ _).mp (by rw [vv];exact f)⟩
  rintro ⟨v,t,f⟩
  exact ⟨rv v,fun w => t ((deep _ _).mp w),(follows _ _ _).mpr f⟩

#print axioms reflect
#print axioms follows
end Mirror95
