import Plus.BorderTheorem
open Poly Poly.Edge Rail20
open Cut20
namespace Border19
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {p m : Nat} {s k t a b x y u v r z i j n w : Int} {ps ds : List Box} {q C D : Box} {c : Cell}
variable {up : Bool}


theorem identity (ps : List Box) : ps.map (orient .y)=ps := by
  induction ps with
  | nil => rfl
  | cons q l ih => rw [List.map_cons,ih];rfl

variable (H : Setup p m s k t ps)
include H

theorem pair (e : exceptions ps=[D]) :
    exceptions (tiles s k t ps)=[cap s k t,D] := by
  rw [show exceptions (tiles s k t ps)=cap s k t::exceptions ps by
    simp [exceptions,tiles,capNotPara H],e]

theorem cut (e : exceptions ps=[D]) : Mate20.seam (tiles s k t ps) := by
  have top : ¬moves (cap s k t) := fun v =>
    capNotPara H ((sortBox (H.grid.ok _ (by simp [tiles]))).mpr (.inl v))
  have f : D∈exceptions ps := by simp [e]
  have v := (linkProps H f).1
  have w : ¬moves D := fun i =>
    (by simpa [exceptions] using f : D∈ps ∧ ¬para D).2 ((sortBox (ok H v)).mpr (.inl i))
  refine ⟨t,.inr ⟨?_,⟨D,by simp [Mate20.center,tiles,w,v],(restBounds H v w).2.2.2.2.2⟩,
    ⟨cap s k t,by simp [Mate20.center,tiles,top],Int.le_refl _⟩⟩⟩
  intro q n
  have z : (q=cap s k t ∨ q∈ps) ∧ ¬moves q := by simpa [Mate20.center,tiles] using n
  rcases z with ⟨rfl|n,h⟩
  · exact .inr (Int.le_refl _)
  exact .inl (restBounds H n h).2.2.2.2.2

theorem amplitude (r : p=3*m+2) (e : exceptions ps=[D]) :
    Two20.imbalance s (cap s k t)=2/(p:Rat) := by
  have j := oneShape H e
  have f : Two20.Caps (cap s k t) D k :=
    ⟨(short H).1,by simp only [cap];omega,by simp only [cap];omega,j.2.2.2.1,by omega⟩
  rw [(Two20.capValue H.grid (pair H e) f).1]
  have a := Rat.intCast_pos.mpr H.grid.side
  have b := Rat.natCast_pos.mpr (show 0<p by omega)
  have g : (p:Int)*k=2*s := by
    have u := H.unit;rw [Int.mul_sub] at u
    rw [show (p:Int)=3*(m:Int)+2 by omega] at u ⊢;grind
  have y := Rat.intCast_inj.mpr g
  rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_natCast,show ((2:Int):Rat)=2 by decide] at y
  have z := Rat.mul_inv_cancel (s:Rat) (by grind)
  have l := Rat.mul_inv_cancel (p:Rat) (by grind)
  rw [Rat.div_def]
  calc
    _ = ((p:Rat)*k)*(s:Rat)⁻¹*(p:Rat)⁻¹ := by grind
    _ = _ := by rw [y];grind

theorem repeated (hp : IsPrime p) (hq : IsPrime (p+2)) (lp : 11≤p) (r : p=3*m+2)
    (e : exceptions ps=[D]) : Mate20.Conclusion p (p/3) s (tiles s k t ps) := by
  have a := oneShape H e
  have x : parallel .y (cap s k t) := .inl (show t=k+(t-k) by omega)
  have v := Mate20.theoremE hp hq lp H.grid (pair H e) (capFive H) a.2.2.2.2 .y x
    (.inr a.2.2.2.1) (amplitude H r e) (by rw [identity];exact .inl (cut H e))
  rw [identity] at v;exact v

end Border19
