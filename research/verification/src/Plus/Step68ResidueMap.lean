import Std
namespace Mass68
set_option maxHeartbeats 1200000

structure Candidate where
  a : Nat
  b : Nat
  c : Nat
  v : Nat
  deriving DecidableEq
structure Residue where
  s : Nat
  u : Nat
  v : Nat
  deriving DecidableEq

-- A natural cutoff B can be floor(lambda*sqrt(A)). Neither conversion
-- depends on the value of B.
def Eligible (A B : Nat) (r : Candidate) :=
  r.v≤r.a ∧ r.a≤r.b ∧ r.b≤r.c ∧ r.v≤B ∧ r.a*r.b+r.b*r.c+r.c*r.a=A+r.v^2
def Region (A B : Nat) (z : Residue) :=
  0<z.s ∧ z.s^2≤2*A ∧ z.v≤z.u ∧ 2*z.u≤z.s ∧ z.v≤B ∧
  z.s∣A+z.u^2+z.v^2 ∧ z.s^2≤A+z.u^2+z.v^2
def encode (r : Candidate) : Residue := ⟨r.a+r.b,r.a,r.v⟩
def side (A : Nat) (z : Residue) := (A+z.u^2+z.v^2)/z.s
def decode (A : Nat) (z : Residue) : Candidate :=
  ⟨z.u,z.s-z.u,side A z-z.u,z.v⟩
variable {A B : Nat} {r : Candidate} {z : Residue}

theorem triangular {u v s : Nat} (a : v≤u) (b : 2*u≤s) (c : s^2≤A+u^2+v^2) :
    s^2≤2*A := by
  have t := Nat.pow_le_pow_left b 2
  rw [Nat.mul_pow] at t
  have := Nat.pow_le_pow_left a 2;omega

theorem positive (p : 0<A) (e : Eligible A B r) : 0<r.a+r.b := by
  unfold Eligible at e
  by_cases q : r.a+r.b=0
  · rw [show r.a=0 by omega,show r.b=0 by omega] at e
    simp at e;omega
  omega

theorem product (e : Eligible A B r) : A+r.a^2+r.v^2=(r.a+r.b)*(r.a+r.c) := by
  have t := e.2.2.2.2;grind
theorem forward (p : 0<A) (e : Eligible A B r) : Region A B (encode r) := by
  have d := positive p e
  have t := product e
  obtain ⟨a,b,c,h,_⟩ := e
  have s : (r.a+r.b)^2≤A+r.a^2+r.v^2 := by
    rw [t,Nat.pow_two];exact Nat.mul_le_mul_left _ (by omega)
  exact ⟨d,triangular a (show 2*r.a≤r.a+r.b by omega) s,a,by unfold encode;dsimp;omega,
    h,⟨r.a+r.c,t⟩,s⟩

theorem leftInverse (p : 0<A) (e : Eligible A B r) : decode A (encode r)=r := by
  have d := positive p e
  have t : side A (encode r)=r.a+r.c := by
    simp only [side,encode,product e,Nat.mul_div_cancel_left _ d]
  unfold decode;rw [t]
  cases r;simp [encode]

theorem inverseBounds (e : Region A B z) :
    z.s*side A z=A+z.u^2+z.v^2 ∧ z.s≤side A z := by
  obtain ⟨p,_,_,_,_,d,b⟩ := e
  have t : z.s*side A z=A+z.u^2+z.v^2 := Nat.mul_div_cancel' d
  refine ⟨t,Nat.le_of_mul_le_mul_left ?_ p⟩
  rw [t,←Nat.pow_two];exact b
theorem backward (e : Region A B z) : Eligible A B (decode A z) := by
  obtain ⟨t,k⟩ := inverseBounds e
  obtain ⟨_,_,a,b,h,_,_⟩ := e
  simp only [Eligible,decode]
  refine ⟨a,by omega,by omega,h,?_⟩
  have u : z.s=z.u+(z.s-z.u) := by omega
  have v : side A z=z.u+(side A z-z.u) := by omega
  rw [u,v] at t
  grind

theorem rightInverse (e : Region A B z) : encode (decode A z)=z := by
  have h := e.2.2.2.1
  have v : z.u+(z.s-z.u)=z.s := by omega
  simp only [encode,decode,v]

theorem bijection (A B : Nat) (p : 0<A) :
    (∀ r, Eligible A B r → Region A B (encode r) ∧ decode A (encode r)=r) ∧
    (∀ z, Region A B z → Eligible A B (decode A z) ∧ encode (decode A z)=z) :=
  ⟨fun _ e => ⟨forward p e,leftInverse p e⟩,fun _ e => ⟨backward e,rightInverse e⟩⟩
end Mass68
