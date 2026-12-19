import DirectionsMod
namespace Prime98
set_option maxHeartbeats 2000000
attribute [local simp] Rat.add_zero Rat.zero_add
open Five
abbrev Factor := Nat × Co

def combine (a : Int) : Co → Co → Co
 | [],q => q
 | c::p,[] => a*c::combine a p []
 | c::p,d::q => (a*c+d)::combine a p q

def multiply : Co → Co → Co
 | [],_ => []
 | c::p,q => combine c q (0::multiply p q)

def polynomial : List Factor → Co
 | [] => [1]
 | f::l => multiply f.2 (polynomial l)

def safe (positive : Bool) (z : Factor) : Bool :=
 if z.1=0 then
   match z.2 with
   | [c,a] => positive && decide (0≤c ∧ 0<a)
   | _ => false
 else test z.1 z.2

variable {x : Rat} {positive : Bool}
theorem combineVal (x : Rat) (a : Int) (p q : Co) :
    val x (combine a p q)=(a:Rat)*val x p+val x q := by
  induction p generalizing q with
  | nil => simp [combine,val]
  | cons c p ih =>
    cases q <;> simp only [combine,val,ih,Rat.intCast_mul,Rat.intCast_add] <;> grind

theorem productVal (x : Rat) (p q : Co) :
    val x (multiply p q)=val x p*val x q := by
  induction p with
  | nil => simp [multiply,val]
  | cons c p ih =>
    simp only [multiply,combineVal,val,ih,Rat.intCast_zero];grind

theorem safeNonzero (u : positive=true → 0<x) {z : Factor} (h : safe positive z=true) :
    val x z.2 ≠ 0 := by
  unfold safe at h
  split at h
  · split at h
    · rename_i c a l
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      have d : (0:Rat)≤(c:Rat) := by simpa using Rat.intCast_le_intCast.mpr h.2.1
      have e : (0:Rat)<(a:Rat) := by simpa using Rat.intCast_lt_intCast.mpr h.2.2
      have w := Rat.mul_pos (u h.1) e
      rw [l]
      simp only [val];grind
    contradiction
  exact impossible h x

theorem noZero (u : positive=true → 0<x) {l : List Factor}
    (h : l.all (safe positive)=true) :
    val x (polynomial l)≠0 := by
  induction l with
  | nil => simp [polynomial,val]
  | cons c l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨f,k⟩ := h
    have p := safeNonzero u f
    rw [polynomial,productVal]
    specialize ih k
    grind

#print axioms noZero
end Prime98
