import Plus.BandLocal
import Plus.BandPower
namespace Band
set_option maxHeartbeats 1700000
variable {α β : Type} {p E F H m Q A d P c C h D J K : Nat}

/-- The patch data state the geometric inputs explicitly. J bounds
    the directed energy per discarded tile. No regularity is implicit. -/
structure Patch (α : Type) (P h D J : Nat) where
  broken : List α
  heavy : List α
  offsets : List (Fin 6 × Fin D × Fin (8*h+1) × Fin (8*h+1))
  code : broken.length=offsets.length
  reversible : offsets.Nodup
  scale : Nat
  positive : 0<scale
  cost : α → Nat
  high : ∀ i∈heavy, scale≤P^4*cost i
  total : (heavy.map cost).sum≤scale*((8*h+1)^2*J*D)

def Regular (g : Graph α β) (x : Patch α P h D J) :=
  ∀ a, a∉x.broken → a∉x.heavy → ∀ b, g.edge a b → g.shape a=g.shape b

def coeff (A J : Nat) := (6+J)*(8*A+1)^2

theorem neighbourhood (g : Graph α β) (x : Patch α P h D J) (H : Regular g x)
    (z : 0<P) (a : h≤A*P^3) :
    g.classes.length≤1+coeff A J*P^10*D := by
  have e := localCount g (x.broken++x.heavy) (fun i hi =>
    H i (fun t => hi (List.mem_append_left _ t)) (fun t => hi (List.mem_append_right _ t)))
  rw [List.length_append,x.code] at e
  have l := ((finite 6).times ((finite D).times ((finite (8*h+1)).times
     (finite (8*h+1))))).pigeon x.reversible
  have r := markov x.heavy x.cost x.scale (P^4) x.positive x.high x.total
  have q := Nat.pow_le_pow_right z (show 0≤3 by decide)
  have w := Nat.pow_le_pow_right z (show 0≤4 by decide)
  rw [Nat.pow_zero] at q w
  have u : 8*h+1≤(8*A+1)*P^3 := by rw [Nat.add_mul,Nat.one_mul, Nat.mul_assoc];omega
  have v := Nat.mul_le_mul u u
  have f := Nat.mul_le_mul (Nat.mul_le_mul_left 6 w) (Nat.mul_le_mul_left D v)
  have k := Nat.mul_le_mul_left (P^4) (Nat.mul_le_mul_right D (Nat.mul_le_mul_right J v))
  rw [Nat.mul_one] at f
  rw [show (8*h+1)^2=(8*h+1)*(8*h+1) by grind] at r
  have j := Nat.add_le_add (Nat.le_trans l f) (Nat.le_trans r k)
  unfold coeff
  have B : x.offsets.length+x.heavy.length≤(6+J)*(8*A+1)^2*P^10*D :=
    Nat.le_trans j (Nat.le_of_eq (by grind))
  omega

theorem combine {n Δ : Nat} (count : n≤1+K*P^10*D)
    (cost : D≤A*(d+F)) (z : 0<P) (defect : p=n+Δ) (d0 : 1+Δ≤d) :
    p≤(1+K*A)*P^10*(d+F) := by
  have f := Nat.mul_le_mul_left (K*P^10) cost
  have y := Nat.pow_le_pow_right z (show 0≤10 by decide)
  rw [Nat.pow_zero] at y
  have h := Nat.mul_le_mul y (show 1+Δ≤d+F by omega)
  rw [Nat.one_mul] at h
  rw [show (1+K*A)*P^10*(d+F)=P^10*(d+F)+K*P^10*(A*(d+F)) by grind]
  omega

theorem sixty {Δ : Nat} (g : Graph α β) (x : Patch α P h D J) (v : Regular g x)
    (z : 0<P) (a : h≤A*P^3) (cost : D≤K*(d+F)) (defect : p=g.classes.length+Δ)
    (d0 : 1+Δ≤d) (b : B p E F H m) (l : m≤Q) (u : Q≤2*m) (f : H≤101*Q^4)
    (e : E≤C*d) (q : 0<Q) (k : Q=c*P^10) (big : 48*(1+coeff A J*K)≤c) :
    p≤2*(1+coeff A J*K)*(1+19417*C*c^5)*P^60*d :=
  absorb q big k (b.estimate q l u f e)
    (combine (neighbourhood g x v z a) cost z defect d0)
#print axioms neighbourhood
#print axioms sixty
end Band
