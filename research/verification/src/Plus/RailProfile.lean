import Plus.RailRise
open Poly Poly.Edge Contact Fork
open Two20
namespace Rail20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z : Int} {ps : List Box} {q C D : Box}

variable (H : Setting p s k t ps C D)
include H

omit H in
theorem climb {F : Int → Int} (d : a≤b) (u : ∀ i,a≤i → i<b → F i≤F (i+1)) :
    F a≤F b := by
  suffices w : ∀ n : Nat,a+n≤b → F a≤F (a+n) by
    have v := w (b-a).toNat (by omega)
    rwa [show a+((b-a).toNat:Int)=b by omega] at v
  intro n t
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.natCast_succ,←Int.add_assoc] at t ⊢
    have := ih (by omega);have := u (a+n) (by omega) t;omega

omit H in
theorem profile {F : Int → Int} (a : 0≤t) (b : t+k≤s) (c : 0<k) (d : r≤s)
    (i : F (-s)=0) (j : F (s-r)=s-k)
    (h : ∀ n,-s≤n → n<s-r → F n≤F (n+1) ∧
      (n<t-s ∨ t+k≤n+r → F (n+1)=F n+1))
    (l : -s≤x) (u : x≤s-r) :
    F x=min t (s+x)+max 0 (x+r-(t+k)) := by
  have left (y : Int) (v : -s≤y) (w : y≤t-s) : F y=s+y := by
    have m := span (f:=fun n => F n-n) v (by
      intro n g l;dsimp only
      have := (h n g (by omega)).2 (.inl (by omega));omega)
    dsimp only at m;omega
  have right (y : Int) (v : t+k-r≤y) (w : y≤s-r) : F y=y+r-k := by
    have m := span (f:=fun n => F n-n) w (by
      intro n g l;dsimp only
      have := (h n (by omega) l).2 (.inr (by omega));omega)
    dsimp only at m;omega
  by_cases v : x≤t-s
  · have := left x l v;omega
  by_cases w : t+k-r≤x
  · have := right x w u;omega
  have := left (t-s) (by omega) (by omega)
  have := right (t+k-r) (by omega) (by omega)
  have n := climb (F:=F) (show t-s≤x by omega) (fun y d e => (h y (by omega) (by omega)).1)
  have m := climb (F:=F) (show x≤t+k-r by omega) (fun y d e => (h y (by omega) (by omega)).1)
  omega

theorem rankFormula (l : Large p) (a : -s≤x) (b : x≤s) (u : -s≤z) (v : z≤s)
    (i : -s≤z-x) (j : z-x≤s) :
    rank s k t ps x z=min t (s+min x z)+max 0 (max x z-(t+k)) := by
  let n := min x z
  let r := max x z-n
  have w : n=min x z := rfl
  have h : r=max x z-n := rfl
  let F := fun y => rank s k t ps (x-n+y) (z-n+y)
  have o : F (-s)=0 := atStart H (by omega) (by omega) (by omega) (by omega) (by omega)
  have e : F (s-r)=s-k := atEnd H (by omega) (by omega) (by omega) (by omega) (by omega)
  have g (y : Int) (f : -s≤y) (m : y<s-r) :
      F y≤F (y+1) ∧ (y<t-s ∨ t+k≤y+r → F (y+1)=F y+1) := by
    have b := rise H l (x:=x-n+y) (z:=z-n+y) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    unfold F;rw [←Int.add_assoc,←Int.add_assoc]
    exact ⟨b.1,fun q => b.2 (by omega)⟩
  have f := profile H.left H.right H.cap.pos (by omega) o e g
    (show -s≤n by omega) (by omega)
  unfold F at f
  rw [show x-n+n=x by omega,show z-n+n=z by omega] at f;omega
end Rail20
