import Plus.StepLawEuler
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1400000
variable {q : Nat} {a b : Int}

def samples : Nat → List Int
  | 0 => []
  | n+1 => ((n+1:Nat):Int)^2::samples n

theorem sampleSize (n : Nat) : (samples n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [samples,List.length_cons,ih]

theorem sampleMem {n : Nat} (h : a∈samples n) :
    ∃ x : Int, 0<x ∧ x≤n ∧ a=x^2 := by
  induction n with
  | zero => simp [samples] at h
  | succ n ih =>
    rw [samples] at h
    rcases List.mem_cons.mp h with rfl|d
    · exact ⟨_,by omega,by omega,rfl⟩
    obtain ⟨x,a,b,e⟩ := ih d
    exact ⟨x,a,by omega,e⟩

theorem smallUnit (u : 0<a) (v : a<q) : ¬(q:Int)∣a := fun e =>
  (Int.not_le.mpr v) (Int.le_of_dvd u e)

theorem apart (p : IsPrime q) (n : Nat) (k : 2*n<q) :
    (samples n).Pairwise (fun x y => ¬(q:Int)∣x-y) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [samples,List.pairwise_cons]
    refine ⟨?_,ih (by omega)⟩
    intro y h d
    obtain ⟨x,a,b,rfl⟩ := sampleMem h
    let z := ((n+1:Nat):Int)
    have t : (q:Int)∣(z-x)*(z+x) := Zig.viaD d (by unfold z;grind)
    exact smallUnit (a:=z+x) (by unfold z;omega) (by unfold z;omega)
      (Zig.remove p (smallUnit (by unfold z;omega) (by unfold z;omega)) t)

def Sq (q : Nat) (a : Int) := ∃ x : Int, (q:Int)∣a-x^2

theorem euler (p : IsPrime q) (o : q%2=1) (u : ¬(q:Int)∣a) :
    Sq q a ↔ (q:Int)∣a^(q/2)-1 := by
  constructor
  · rintro ⟨x,h⟩
    have w : ¬(q:Int)∣x := fun v => u (Zig.viaD
      (Int.dvd_add h (Int.dvd_mul_of_dvd_left (c:=x) v)) (by grind))
    exact Zig.viaD (Int.dvd_add (congrPow h (q/2)) (fermat p o x w)) (by grind)
  intro h
  apply Classical.byContradiction
  intro d
  have k : (a::samples (q/2)).Pairwise (fun x y => ¬(q:Int)∣x-y) := by
    refine List.pairwise_cons.mpr ⟨?_,apart p _ (by omega)⟩
    intro b r t
    obtain ⟨x,_,_,rfl⟩ := sampleMem r
    exact d ⟨x,t⟩
  have l := p.1
  have w := rootBound p (minusOne (show 0<q/2 by omega)) _ k (by
    intro b r
    rcases List.mem_cons.mp r with rfl|t
    · exact h
    obtain ⟨x,k,v,rfl⟩ := sampleMem t
    exact fermat p o _ (smallUnit k (by omega)))
  rw [List.length_cons,sampleSize] at w
  omega
end Local05
