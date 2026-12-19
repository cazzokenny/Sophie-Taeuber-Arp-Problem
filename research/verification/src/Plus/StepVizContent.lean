import Plus.StepVizRigid
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

open Poly.Frame
variable {K : Type} [Field K]

theorem gcdVanishing (K : Type) [Field K] (a b : Nat) (u : (a:K)=0) (v : (b:K)=0) :
    (a.gcd b:K)=0 := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases g : a=0
    · simpa [g] using v
    rw [Nat.gcd_rec]
    apply ih _ (Nat.mod_lt b (by omega)) a _ u
    have z := congrArg (fun m : Nat => (m:K)) (Nat.mod_add_div b a)
    dsimp only at z
    rw [Semiring.natCast_add,Semiring.natCast_mul,u,v] at z;grind

theorem commonZeroCast (K : Type) [Field K] (L : List Nat) (h : ∀ i∈L,(i:K)=0) :
    (common L:K)=0 := by
  induction L with
  | nil => simp [common];grind
  | cons a L ih =>
    exact gcdVanishing K a _ (h a (by simp)) (ih (fun i t => h i (by simp [t])))

theorem capNZ (w : Large K) : (cap:K)≠0 := by
  have a := w 2 (by decide) (by decide)
  have b := w 3 (by decide) (by decide)
  have c := w 5 (by decide) (by decide)
  have d := w 7 (by decide) (by decide)
  have e := w 11 (by decide) (by decide)
  rw [show cap = 2*2*2*2*2*2*2*2*3*3*3*3*5*5*5*5*5*7*7*11 by decide]
  simp only [Semiring.natCast_mul]
  repeat' first | exact a | exact b | exact c | exact d | exact e | apply productNZ

theorem absCast {n : Int} (h : (n:K)=0) : (n.natAbs:K)=0 := by
  rw [←Ring.intCast_natCast]
  by_cases l : 0≤n
  · rw [Int.natAbs_of_nonneg l,h]
  have t := Int.natAbs_of_nonneg (by omega : 0≤ -n)
  rw [Int.natAbs_neg] at t;rw [t];grind

theorem obstruction (w : Large K) {i j : Nat} (a : i∈ints) (b : j∈both) (l : i<j)
    (e : (alpha i:K)=(alpha j:K))
    (p : ∀ h∈ints,(f[h]!:K)≠0 → (entry i h:K)=(entry j h:K)) : False := by
  have t : ∀ x∈differences i j,(x:K)=0 := by
    intro x u
    rcases List.mem_cons.mp u with rfl|v
    · apply absCast;grind
    obtain ⟨h,k,rfl⟩ := List.mem_map.mp v
    apply absCast
    by_cases s : (f[h]!:K)=0
    · rw [Ring.intCast_mul,s];grind
    have := p _ k s;rw [Ring.intCast_mul];grind
  have d := List.all_eq_true.mp gcdCheck i a
  obtain ⟨m,r⟩ := of_decide_eq_true (List.all_eq_true.mp d j b) l
  apply capNZ w
  rw [r,Semiring.natCast_mul,commonZeroCast K _ t];grind

theorem foldZero (K : Type) [Field K] (L : List Int) (z : Int)
    (e : (z:K)=0 ∨ ∃ t∈L,(t:K)=0) : ((L.foldl (· * ·) z:Int):K)=0 := by
  induction L generalizing z with
  | nil => simpa using e
  | cons a L ih =>
    rw [List.foldl_cons]
    apply ih
    rcases e with h|⟨t,k,g⟩
    · left;rw [Ring.intCast_mul,h];grind
    rcases List.mem_cons.mp k with rfl|l
    · left;rw [Ring.intCast_mul,g];grind
    exact .inr ⟨t,l,g⟩

theorem readF (i : Nat) (a : i∈ints) : f[i]! =witnessProduct i := by
  have h : ints.all (fun j => f[j]! ==witnessProduct j)=true := by decide +kernel
  exact eq_of_beq (List.all_eq_true.mp h i a)

theorem singletonTest {i j : Nat} (a : i∈ints) (b : j∈both) (t : (f[i]!:K)≠0)
    (e : (alpha i:K)=(alpha j:K)) : j=i := by
  by_cases k : j=i
  · exact k
  apply False.elim;apply t
  rw [readF i a]
  apply foldZero
  exact .inr ⟨alpha i-alpha j,List.mem_map.mpr ⟨j,by simp [b,k],rfl⟩,by grind⟩
end Frame09
