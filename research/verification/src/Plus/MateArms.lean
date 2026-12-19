import Plus.MateProjection
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
open Cut20
open Join20
namespace Mate20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable {N : Nat} {top : Bool} {d : Box}

variable {l : List Box} {P : Nat} {A B E₀ : Rat} {F₁ G₁ : Int → Rat}

variable (H : Frame p N s k t ps C D)
include H


theorem actualWidth (q : Box) : spanR s (breadth q)=W p N*(tileRect s k t q).w := by
  have y := rectWidth H.toAssembly q
  have v := Rat.natCast_pos.mpr H.size
  have a := Rat.intCast_pos.mpr H.grid.side
  have r : W p N*(p:Rat)=((3*N:Nat):Rat) := by
    unfold W;rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (by grind),Rat.mul_one]
  have z : (p:Int)*(s-k)=((3*N:Nat):Int)*s := by simpa using H.ratio
  have c := Rat.intCast_inj.mpr z
  rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_natCast,←r] at c
  have w : ((s-k:Int):Rat)=W p N*s :=
    Two20.mulCancel (show (p:Rat)≠0 by grind) (by grind)
  rw [w] at y
  apply Two20.mulCancel (show (s:Rat)≠0 by grind)
  unfold spanR
  rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (by grind),Rat.mul_one];grind

theorem actualHeight (q : Box) : spanR s (q.d-q.c)=(tileRect s k t q).h := by
  have y := rectHeight H.toAssembly q
  apply Two20.mulCancel (show (s:Rat)≠0 by have := Rat.intCast_pos.mpr H.grid.side;grind)
  unfold spanR;rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (by have := Rat.intCast_pos.mpr H.grid.side;grind),
    Rat.mul_one,y]

theorem onSheet (m : q∈ps) (v : moves q) : tileRect s k t q∈sheet s k t (band q) ps :=
  List.mem_map_of_mem (List.mem_filter.mpr ⟨m,taken.mpr ⟨v,rfl⟩⟩)

theorem prescribed (m : q∈ps) (v : moves q)
    (f : target p N top (spanR s (breadth q)) (spanR s (q.d-q.c))) :
    (tileRect s k t q).w=Rect.terminal (N-1) ∨ (tileRect s k t q).h=Rect.terminal (N-1) := by
  have j := square H.toAssembly (band q)
  have := H.count;have := H.lower
  have w := (j.punit (onSheet H m v) H.prime (by omega)).1
  rw [actualWidth H,actualHeight H] at f
  obtain ⟨x,y⟩ := ordered H.lower H.count H.prime w f
  have i := stretchPositive H.lower H.count
  cases top
  · exact .inr y
  exact .inl (Two20.mulCancel (show W p N≠0 by grind) (by rw [Rat.mul_comm _ (W p N),x,Rat.mul_comm];rfl))

theorem liftCopy (m : d∈ps.filter (takePart (band q)))
    (f : target p N top (spanR s (breadth q)) (spanR s (q.d-q.c)))
    (r : sameSize (tileRect s k t d) (tileRect s k t q)) : copyOf p N s top d := by
  have v := (taken.mp (List.mem_filter.mp m).2).1
  left;refine ⟨v,?_⟩
  rw [actualWidth H,actualHeight H,r.1,r.2,←actualWidth H,←actualHeight H];exact f

theorem twice (c : conditionE p s ps) (m : q∈ps) (f : copyOf p N s top q) :
    ∃ u v,[u,v].Sublist ps ∧ copyOf p N s top u ∧ copyOf p N s top v ∧ Cong u v := by
  obtain ⟨v,z⟩ := locate H c m f
  obtain ⟨a,b,h,i,j⟩ := forcePair (square H.toAssembly (band q)) (onSheet H m v) (prescribed H m v z)
  obtain ⟨x,y,l,r,t⟩ := unmapPair h
  rw [←r] at i;rw [←t] at j
  have l1 := l.subset (show x∈[x,y] by simp)
  have l2 := l.subset (show y∈[x,y] by simp)
  obtain ⟨u,o⟩ := List.mem_filter.mp l1
  obtain ⟨u',o'⟩ := List.mem_filter.mp l2
  exact ⟨x,y,l.trans List.filter_sublist,liftCopy H l1 z i,liftCopy H l2 z j,
    equalWidth H.toAssembly u (taken.mp o).1 u' (taken.mp o').1 (i.1.trans j.1.symm)⟩
end Mate20
