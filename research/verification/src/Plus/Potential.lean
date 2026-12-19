import Plus.LocalRing
open Poly
namespace Contact
set_option maxHeartbeats 1300000
structure Point where
  x : Rat
  y : Rat
def Point.z (a : Point) := a.x+a.y
def det (a b : Point) := a.x*b.y-a.y*b.x
def line (a b : Point) := b.x=a.x ∨ b.y=a.y ∨ b.z=a.z
def low (p : Nat) (a b : Point) :=
  (b.x=a.x ∧ O p a.x) ∨ (b.y=a.y ∧ O p a.y) ∨ (b.z=a.z ∧ O p a.z)

open Classical in
noncomputable def F (p : Nat) (a : Point) :=
  if O p a.x then a.x*a.y else if O p a.y then -(a.x*a.y)
    else if O p a.z then a.z*a.y else 0
noncomputable def cost (p : Nat) (a b : Point) := det a b+F p a-F p b
variable {p : Nat} {a b : Point}
theorem Fx (h : O p a.x) : O p (F p a-a.x*a.y) := by
  rw [F,if_pos h];exact (O.zero _).change (by grind)

theorem Fy (h : O p a.y) : O p (F p a+a.x*a.y) := by
  rw [F];split
  · rename_i u;exact (u.mul h).add (u.mul h)
  · exact (O.zero _).change (by grind)

theorem Fz (h : O p a.z) : O p (F p a-a.z*a.y) := by
  rw [F];split
  · rename_i u
    have v : O p a.y := (h.sub u).change (by unfold Point.z;grind)
    exact (u.mul v).sub (h.mul v)
  split
  · rename_i v
    have u : O p a.x := (h.sub v).change (by unfold Point.z;grind)
    exact (u.mul v).neg.sub (h.mul v)
  exact (O.zero _).change (by grind)

theorem costLow (w : low p a b) : O p (cost p a b) := by
  unfold cost det
  rcases w with ⟨e,u⟩|⟨e,u⟩|⟨e,u⟩
  · have v := Fx (a:=b) (p:=p) (by rwa [e])
    exact ((Fx u).sub v).change (by rw [e];grind)
  · have v := Fy (a:=b) (p:=p) (by rwa [e])
    exact ((Fy u).sub v).change (by rw [e];grind)
  · have v := Fz (a:=b) (p:=p) (by rwa [e])
    apply ((Fz u).sub v).change
    unfold Point.z at *
    have := congrArg (fun t => t*a.y) e;dsimp only at this;grind

theorem costClose (dx : O p (b.x-a.x)) (dy : O p (b.y-a.y)) (d : O p (det a b)) :
    O p (cost p a b) := by
  have dz : O p (b.z-a.z) := (dx.add dy).change (by unfold Point.z;grind)
  have f1 := O.shift dx;have f2 := O.shift dy;have f3 := O.shift dz
  have m : O p (F p b-F p a) := by
    by_cases u : O p a.x
    · have g := u.mul dy
      have k : O p (b.x*b.y-a.x*a.y) :=
        (((g.add g).add (dx.mul dy)).sub d).change (by unfold det;grind)
      exact (((Fx (f1.mp u)).sub (Fx u)).add k).change (by grind)
    by_cases v : O p a.y
    · have g := v.mul dx
      have k : O p (b.x*b.y-a.x*a.y) :=
        (((g.add g).add (dx.mul dy)).add d).change (by unfold det;grind)
      exact (((Fy (f2.mp v)).sub (Fy v)).sub k).change (by grind)
    by_cases w : O p a.z
    · have g := w.mul dy
      have k : O p (b.z*b.y-a.z*a.y) :=
        (((g.add g).add (dz.mul dy)).sub d).change (by unfold det Point.z;grind)
      exact (((Fz (f3.mp w)).sub (Fz w)).add k).change (by grind)
    simp only [F,←f1,←f2,←f3,if_neg u,if_neg v,if_neg w]
    exact (O.zero _).change (by grind)
  exact (d.sub m).change (by unfold cost;grind)

theorem sparse (hp : IsPrime p) (e : line a b) (w : low p a b ∨ O p (det a b)) :
    O p (cost p a b) := by
  by_cases z : low p a b
  · exact costLow z
  have h := w.resolve_left z
  rcases e with t|t|t
  · have dy := O.cancel hp (x:=a.x) (y:=b.y-a.y) (fun u => z (.inl ⟨t,u⟩))
      (h.change (by unfold det;rw [t];grind))
    exact costClose ((O.zero p).change (by rw [t];grind)) dy h
  · have dx := O.cancel hp (x:=a.y) (y:=b.x-a.x) (fun u => z (.inr (.inl ⟨t,u⟩)))
      (h.neg.change (by unfold det;rw [t];grind))
    exact costClose dx ((O.zero p).change (by rw [t];grind)) h
  · have dy := O.cancel hp (x:=a.z) (y:=b.y-a.y) (fun u => z (.inr (.inr ⟨t,u⟩)))
      (h.change (by
        unfold det Point.z;unfold Point.z at t
        have := congrArg (fun x => x*a.y) t;dsimp only at this;grind))
    exact costClose (dy.neg.change (by unfold Point.z at t;grind)) dy h
#print axioms sparse
end Contact
