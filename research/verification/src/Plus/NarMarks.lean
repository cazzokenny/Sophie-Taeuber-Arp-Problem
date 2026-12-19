import Plus.NarWitness
namespace Patch15
set_option maxHeartbeats 2000000

/-- A collision-free reduction suffices. The modulus is just a space
    parameter and there is no primality requirement. -/
def index : Key → Nat
  | .box h => h.natAbs%20011
  | .trap h => 20011+h.natAbs%20011
  | .five => 40022

def scan : List Key → Nat → Bool
  | [],_ => true
  | a::t,s => !s.testBit (index a) && scan t (s ||| (1 <<< index a))

theorem sound {l : List Key} {s : Nat} (h : scan l s=true) :
    l.Nodup ∧ ∀ a∈l, s.testBit (index a)=false := by
  induction l generalizing s with
  | nil => simp
  | cons x t ih =>
    simp only [scan,Bool.and_eq_true] at h
    obtain ⟨d,r⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨?_,d⟩,?_⟩
    · intro m
      have b := r x m
      rw [Nat.testBit_or,Nat.testBit_shiftLeft] at b
      simp at b
    intro a m
    rcases List.mem_cons.mp m with v|v
    · subst a;simpa using h.1
    have y := r a v
    rw [Nat.testBit_or] at y
    exact (Bool.or_eq_false_iff.mp y).1

def rangeTest (l : List Key) := scan l 0
theorem allDifferent {c : Code} (u : rangeTest (c.omit++c.keys)=true) : c.unique := by
  obtain ⟨_,v,t⟩ := List.nodup_append.mp (sound u).1
  exact ⟨v,fun x h y => t x h x y rfl⟩
end Patch15
