import Plus.More67Prime
namespace More67
open Narrow Poly
set_option maxHeartbeats 1700000

abbrev Factors := List (Nat × Nat)

def total : Factors → Nat
  | [] => 1
  | (q,e)::fs => q^e*total fs

def bound (k b : Nat) := 576*k*b / (prime-24*k^2)

def visits (B : Nat) : Factors → Nat → List Nat
  | [],d => if Nat.ble (d^3) B then [d] else []
  | (q,e)::fs,d =>
    if Nat.ble (d^3) B then
      (List.range (e+1)).flatMap fun i => visits B fs (d*q^i)
    else []

/-- Multiply a linear congruence by a supplied integer. Its right side
then misses the entire allowed open interval, without a search over n. -/
def rejects (k a b v w : Nat) :=
  let m := prime*v
  let r := 576*a*w%m
  let s := 24*(24*b/v)*w%m
  let high := s*k*v
  if s==0 then !(r==0) else Nat.ble high m && (r==0 || Nat.ble high r)

def many (k a b : Nat) : List Nat → List Nat → Bool
  | [],_ => true
  | _::_,[] => false
  | v::vs,w::ws => rejects k a b v w && many k a b vs ws

def checks (k a b : Nat) (fs : Factors) (ds ws : List Nat) :=
  many k a b (ds.flatMap (visits (bound k b) fs)) ws

def ClearAt (k a b v : Nat) : Prop :=
  ∀n : Nat, 0<n → n<k*v →
    (576*a)%(prime*v) ≠ (24*(24*b/v)*n)%(prime*v)

def ClearList (k a b : Nat) (fs : Factors) (ds : List Nat) :=
  ∀d∈ds,∀v∈visits (bound k b) fs d,ClearAt k a b v

variable {k a b v w : Nat} {ds ws vs : List Nat} {fs : Factors}

theorem rejection (h : rejects k a b v w=true) : ClearAt k a b v := by
  intro n p u e
  let m := prime*v
  let s := 24*(24*b/v)*w%m
  have q : 576*a*w%m=s*n%m := by
    unfold s m
    rw [Nat.mul_mod (576*a),e,←Nat.mul_mod (24*(24*b/v)*n) w,Nat.mul_right_comm,
        Nat.mul_mod (24*(24*b/v)*w%(prime*v)) n,Nat.mod_mod,←Nat.mul_mod]
  change (if s==0 then !(576*a*w%m==0)
    else Nat.ble (s*k*v) m && (576*a*w%m==0 || Nat.ble (s*k*v) (576*a*w%m)))=true at h
  rw [q] at h
  by_cases z : s=0
  · simp [z] at h
  simp only [beq_iff_eq,z,if_false,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at h
  have y : s*n<s*k*v := by rw [Nat.mul_assoc];exact Nat.mul_lt_mul_of_pos_left u (by omega)
  have := Nat.mul_pos (by omega : 0<s) p
  rw [Nat.mod_eq_of_lt (by omega : s*n<m)] at h
  omega

theorem many_ok (h : many k a b vs ws=true) : ∀v∈vs,ClearAt k a b v := by
  induction vs generalizing ws with
  | nil => simp
  | cons v vs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [many,Bool.and_eq_true] at h
      intro z g
      rcases List.mem_cons.mp g with rfl|m
      · exact rejection h.1
      exact ih h.2 z m

theorem checks_ok (h : checks k a b fs ds ws=true) : ClearList k a b fs ds :=
  fun _ d _ v => many_ok h _ (List.mem_flatMap.mpr ⟨_,d,v⟩)

theorem ClearList.join {l r : List Nat} (h : ClearList k a b fs l) (g : ClearList k a b fs r) :
    ClearList k a b fs (l++r) :=
  fun x v => (List.mem_append.mp v).elim (h x) (g x)
end More67
