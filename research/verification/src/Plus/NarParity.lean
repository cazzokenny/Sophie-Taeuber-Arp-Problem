import Plus.NarZero
namespace Strip
open Poly Patch15 Narrow
set_option maxHeartbeats 1700000
variable {p : Nat} {A x y d m : Int}

def fac : Nat → Int
  | 0 => 1
  | n+1 => (n+1:Int)*fac n

theorem facPos (n : Nat) : 0<fac n := by
  induction n with
  | zero => decide
  | succ n h => rw [fac];exact Int.mul_pos (by omega) h

theorem facFree (hp : IsPrime p) {n : Nat} (h : n<p) : ¬(p:Int)∣fac n := by
  induction n with
  | zero => rw [fac];exact interval (by decide) (by have := hp.1;omega)
  | succ n ih => rw [fac];exact prod hp (interval (by omega) (by omega)) (ih (by omega))

theorem divPart (hp : IsPrime p) (g : 0<m) (h : m<p) :
    (p:Int)∣m*d ↔ (p:Int)∣d :=
  ⟨Zig.remove hp (interval g h),Int.dvd_mul_of_dvd_right⟩

def Different (p : Nat) (x y : Int) := ((p:Int)∣x ↔ ¬(p:Int)∣y)
def Room (p : Nat) (A x y : Int) (k : Key) :=
  ∃ u v : Int, 0<u ∧ 0<v ∧ u<x ∧ v≤y ∧ u*v=A ∧ k=.box (u+v) ∧
    ((p:Int)∣u ↔ (p:Int)∣x) ∧ ((p:Int)∣v ↔ (p:Int)∣y)

theorem nextRoom {k : Key} (a : 0<d) (b : (p:Int)∣(x-d) ↔ (p:Int)∣x)
    (t : Room p A y (x-d) k) : Room p A x y k := by
  obtain ⟨u,v,l,r,h,j,e,g,q,s⟩ := t
  exact ⟨v,u,r,l,by omega,by omega,by rw [Int.mul_comm,e],by rw [Int.add_comm];exact g,s.trans b,q⟩

theorem unequal {k : Key} (r : Different p x y) (b : (p:Int)∣(x-d) ↔ (p:Int)∣x)
    (g : d*y=A) (t : Room p A y (x-d) k) : Key.box (d+y)≠k := by
  obtain ⟨u,v,_,_,h,_,e,f,_,s⟩ := t
  rw [f]
  intro w
  injection w with z
  have j : d=u := Int.eq_of_mul_eq_mul_left (show y-u≠0 by omega) (by grind)
  have q : v=y := by omega
  have a := (s.trans b).trans r
  grind
end Strip
