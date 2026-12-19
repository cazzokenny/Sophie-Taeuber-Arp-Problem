import Plus.MateWeight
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


theorem scaledProduct (p : Nat) (s x y : Int) :
    rescale p s (x*y)=(p:Rat)*spanR s x*spanR s y := by
  unfold rescale spanR;rw [Rat.intCast_mul];grind

theorem scaledCancel (p : Nat) (h : 0<s) (x : Int) :
    rescale p s x*(s:Rat)*(s:Rat)=p*(x:Rat) := by
  have r := Rat.inv_mul_cancel (s:Rat) (by have := Rat.intCast_pos.mpr h;grind)
  unfold rescale
  calc
    _ = p*(x:Rat)*((s:Rat)⁻¹*s)*((s:Rat)⁻¹*s) := by grind
    _ = _ := by rw [r];grind

variable (H : Frame p N s k t ps C D)
include H

theorem ordinary (i : (p:Int)*x=3*s*s) : rescale p s x=3 := by
  have a := Rat.intCast_pos.mpr H.grid.side
  have w := Rat.intCast_inj.mpr i
  simp only [Rat.intCast_mul,Rat.intCast_natCast,show ((3:Int):Rat)=3 by decide] at w
  apply Two20.mulCancel (show (s:Rat)≠0 by grind)
  apply Two20.mulCancel (show (s:Rat)≠0 by grind)
  rw [scaledCancel _ H.grid.side,w]

theorem cornerResidue (i : (p:Int)*((p:Int)*x-2*s*s)=((p:Int)+2)*s*s) :
    tiny (p+2) (rescale p s x-2) := by
  have a := Rat.intCast_pos.mpr H.grid.side
  have b := Rat.natCast_pos.mpr H.size
  have w := Rat.intCast_inj.mpr i
  simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_sub,Rat.intCast_add,
    show ((2:Int):Rat)=2 by decide] at w
  have f : (rescale p s x-2)*(p:Rat)=p+2 := by
    apply Two20.mulCancel (show (s:Rat)≠0 by grind)
    apply Two20.mulCancel (show (s:Rat)≠0 by grind)
    have l := scaledCancel p H.grid.side x
    rw [←l] at w;grind
  refine ⟨_,Rect.less H.twin H.size (show p<p+2 by omega),?_⟩
  apply Two20.mulCancel (show (p:Rat)≠0 by grind)
  rw [f,Rat.mul_assoc,Rat.inv_mul_cancel _ (by grind),Rat.natCast_add]
  rw [show ((2:Nat):Rat)=2 by decide];grind

theorem fullPrice (m : q∈center ps) :
    tiny (p+2) (rescale p s ((q.b-q.a)*(q.f-q.e))-(worth q:Rat)) := by
  have u := H.grid.areas q (coreMem.mp m).1
  rcases casesAt H m with ⟨j,h⟩|⟨j,h⟩
  · rw [worth,if_pos j,ordinary H (by unfold still at h;unfold Box.area at u;grind)]
    apply (tiny.zero _).change;rw [show ((3:Nat):Rat)=3 by decide];grind
  rw [worth,if_neg j,show ((2:Nat):Rat)=2 by decide]
  have w : q.area=2*(q.b-q.a)*(q.f-q.e)-k*k := by
    have c := H.cap
    obtain ⟨_,_,_,_,_⟩ := c
    unfold Box.area;rcases h with rfl|rfl <;> grind
  rw [w] at u
  apply cornerResidue H
  have v := congrArg (fun n : Int => n*(p:Int)) u
  have r := congrArg (fun n : Int => n*n) H.thick
  dsimp only at v r;grind
end Mate20
