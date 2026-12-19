import Plus.NarRows
open Poly
namespace Narrow
set_option maxHeartbeats 2100000
variable {r : Row} {N R w b A : Int} {ts : List Cell}

def OnGrid (r : Row) (N : Int) := 0<N ∧ ∀ x∈r.depths, D∣N*x

/-- Heights and long bases are computed directly from the recorded depths. -/
def Inputs (r : Row) (N w b A : Int) :=
  D*w=N*r.f ∧ 2*D*b=N*(2*D+4*r.f-2*r.a-2*r.e) ∧ prime*A=3*N^2

def Refines (r : Row) (N : Int) (ts : List Cell) :=
  OnGrid r N ∧ ∃ w b A, Inputs r N w b A ∧ Tree A (.trap w b) r.k ts

def Builds (r : Row) (N : Int) (ts : List Cell) :=
  OnGrid r N ∧ ∃ w b A, Inputs r N w b A ∧ Strips A w b r.k ts

theorem Builds.realizes (g : Builds r N ts) : Refines r N ts := by
  obtain ⟨h,w,b,A,e,t⟩ := g
  exact ⟨h,w,b,A,e,t.tree⟩

theorem primitive (h : r∈rows) : OnGrid r N ↔ ∃R, 0<R ∧ N=4*prime*R := by
  have a := checkedRow h
  unfold Valid at a
  have p : (0:Int)<prime := by decide
  constructor
  · rintro ⟨l,t⟩
    have c : r.a.natAbs.gcd D.natAbs=1 := by exact a.2.2.2.2.2.2.2.2.2.2.1
    have d := t r.a (by simp [Row.depths])
    rw [Int.mul_comm N] at d
    obtain ⟨z,u⟩ := Zig.removeC (show D.natAbs.Coprime r.a.natAbs from
      Nat.Coprime.symm c) d
    unfold D at u
    exact ⟨z,Int.lt_of_mul_lt_mul_left (a:=4*prime) (by grind) (by omega),u⟩
  rintro ⟨z,l,rfl⟩
  exact ⟨Int.mul_pos (by omega) l,fun x _ => ⟨z*x,by unfold D;grind⟩⟩

theorem atSide (h : r∈rows) (e : N=4*prime*R) : Inputs r N w b A ↔
    w=48*r.k*R ∧ b=(prime+24*r.k)*R ∧ A=48*R^2*prime := by
  have t := checkedRow h
  unfold Valid at t
  have x : r.f=48*r.k := by exact t.2.2.2.2.2.2.2.2.1
  have y : 2*D+4*r.f-2*r.a-2*r.e=2*(prime+24*r.k) := by exact t.2.2.2.2.2.2.2.2.2.1
  have P : (0:Int)<prime := by decide
  unfold Inputs
  rw [y,x,e]
  clear t h x y e
  unfold D
  constructor
  · rintro ⟨d,a,f⟩
    exact ⟨Int.eq_of_mul_eq_mul_left (show 4*(prime:Int)≠0 by omega) (by grind),
      Int.eq_of_mul_eq_mul_left (show 8*(prime:Int)≠0 by omega) (by grind),
      Int.eq_of_mul_eq_mul_left (show (prime:Int)≠0 by omega) (by grind)⟩
  rintro ⟨rfl,rfl,rfl⟩;exact ⟨by grind,by grind,by grind⟩

theorem datum (h : r∈rows) (l : 0<R) : Frame prime r.k R (48*r.k*R) (48*R^2) := by
  have t := checkedRow h
  exact ⟨prime_ok,by decide,t.1,l,t.2.1,rfl,rfl⟩
end Narrow
