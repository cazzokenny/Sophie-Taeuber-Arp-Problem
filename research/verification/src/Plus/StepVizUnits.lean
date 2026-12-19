import Plus.StepVizReceiver
import Plus.Threshold
import Plus.StepLawUnits
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

open Poly Exact
variable {p m r : Nat} {x y : Rat}
def LocalUnit (p : Nat) (x : Rat) := ∃ a b : Int,¬(p:Int)∣a ∧ ¬(p:Int)∣b ∧ (b:Rat)*x=a

theorem smallNat {n : Nat} (a : 0<n) (h : n<p) : ¬(p:Int)∣(n:Int) :=
  fun k => Nat.not_le.mpr h (Nat.le_of_dvd a (Int.natCast_dvd_natCast.mp k))

theorem localNat {n : Nat} (a : 0<n) (h : n<p) : LocalUnit p n :=
  ⟨n,1,smallNat a h,smallNat (n:=1) (by decide) (by omega),by
    simp only [Rat.intCast_natCast];grind⟩

theorem LocalUnit.mul (hp : IsPrime p) (a : LocalUnit p x) (b : LocalUnit p y) :
    LocalUnit p (x*y) := by
  obtain ⟨m,n,k,g,z⟩ := a
  obtain ⟨s,t,u,v,w⟩ := b
  refine ⟨m*s,n*t,Local05.unitMul hp k u,Local05.unitMul hp g v,?_⟩
  rw [Rat.intCast_mul,Rat.intCast_mul,←z,←w];grind

theorem LocalUnit.neg (a : LocalUnit p x) : LocalUnit p (-x) := by
  obtain ⟨m,n,k,g,z⟩ := a
  exact ⟨-m,n,fun t => k (Int.dvd_neg.mp t),g,by rw [Rat.intCast_neg,←z];grind⟩

theorem LocalUnit.quot (hp : IsPrime p) (h : LocalUnit p (x*y)) (v : LocalUnit p y) :
    LocalUnit p x := by
  obtain ⟨a,b,l,u,e⟩ := h
  obtain ⟨m,n,k,g,z⟩ := v
  refine ⟨a*n,b*m,Local05.unitMul hp l g,Local05.unitMul hp u k,?_⟩
  rw [Rat.intCast_mul,Rat.intCast_mul,←e,←z];grind

theorem armUnit (d : Data p m r) (hp : IsPrime p) (j : Nat) (l : 1≤j) (t : j≤m+1) :
    LocalUnit p (d.u j) := by
  have u := hp.1
  have n := d.nmin
  have k := d.cnt
  have a := d.rem
  have e : LocalUnit p 1 := by simpa using localNat (n:=1) (by decide) (by omega : 1<p)
  have b := localNat (n:=m) (by omega) (by omega : m<p)
  have g : LocalUnit p d.D := LocalUnit.quot hp (by rw [d.mD];exact e) b
  suffices v : ∀ i : Nat,∀ z,1≤z → z+i=m+1 → LocalUnit p (d.u z) from v (m+1-j) j l (by omega)
  intro i
  induction i with
  | zero =>
    intro z _ h
    rw [show z=m+1 by omega,d.uTop];exact e
  | succ i ih =>
    intro z lz h
    apply LocalUnit.quot hp _ (ih (z+1) (by omega) (by omega))
    rw [d.uLaw.product z lz (by omega),Rat.add_zero]
    exact (localNat (by omega : 0<z) (by omega : z<p)).mul hp g

theorem altUnit (d : Data p m r) (hp : IsPrime p) (j : Nat) (l : 1≤j) (t : j≤m+1) :
    LocalUnit p ((p:Rat)*d.v j) := by
  have k := d.cnt;have n := d.nmin;have a := d.rem
  have g : (p:Rat)*d.W=(↑(3*m:Nat):Rat) := by
    rw [d.weight,Rat.natCast_mul]
    have := d.area;grind
  unfold Data.v;rw [←Rat.mul_assoc,g]
  exact (localNat (by omega : 0<3*m) (by omega : 3*m<p)).mul hp (armUnit d hp j l t)

def Sync (p : Nat) (x y : Rat) :=
  (LocalUnit p x ∧ LocalUnit p ((p:Rat)*y)) ∨
  (LocalUnit p ((p:Rat)*x) ∧ LocalUnit p y)

theorem synchronized (d : Data p m r) (hp : IsPrime p) (l : 24≤m) :
    Sync p (d.X true 24) (d.X true 25) := by
  have a := armUnit d hp 24 (by decide) (by omega)
  have b := armUnit d hp 25 (by decide) (by omega)
  have c := altUnit d hp 24 (by decide) (by omega)
  have e := altUnit d hp 25 (by decide) (by omega)
  unfold Data.X Sync;split <;> split <;> grind
end Frame09
