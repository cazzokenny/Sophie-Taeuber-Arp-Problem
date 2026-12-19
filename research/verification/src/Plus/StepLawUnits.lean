import Plus.StepLawResidues
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1300000
variable {q : Nat} {a b c : Int}

theorem oddPrime (p : IsPrime q) (l : 2<q) : q%2=1 := by
  have t := p.2 2 (by decide) l
  omega

theorem unitMul (p : IsPrime q) (u : ¬(q:Int)∣a) (v : ¬(q:Int)∣b) :
    ¬(q:Int)∣a*b := fun e => v (Zig.remove p u e)

theorem invMod (p : IsPrime q) (h : ¬(q:Int)∣a) : ∃ b, (q:Int)∣a*b-1 := by
  by_cases r : q=2
  · subst q;exact ⟨1,by omega⟩
  have g := p.1
  have e := fermat p (oddPrime p (by omega)) a h
  obtain ⟨k,u⟩ := Nat.exists_eq_succ_of_ne_zero (show q/2≠0 by omega)
  rw [u,Int.pow_succ] at e
  exact ⟨a*(a^2)^k,Zig.viaD e (by grind)⟩

theorem solve (p : IsPrime q) (h : ¬(q:Int)∣a) (c : Int) :
    ∃ b, (q:Int)∣a*b-c := by
  obtain ⟨x,k⟩ := invMod p h
  exact ⟨x*c,Zig.viaD (Int.dvd_mul_of_dvd_left (c:=c) k) (by grind)⟩

theorem powerDiv (a : Int) {m n : Nat} (e : m≤n) : a^m∣a^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [Int.pow_add]
  exact Int.dvd_mul_right _ _

theorem baseDiv {q : Nat} {n : Nat} (l : 0<n) : (q:Int)∣(q:Int)^n :=
  by simpa only [Int.pow_one] using powerDiv (q:Int) l

theorem inversePower (p : IsPrime q) (h : ¬(q:Int)∣a) (n : Nat) :
    ∃ b, (q:Int)^n∣a*b-1 := by
  induction n with
  | zero => exact ⟨1,by simp⟩
  | succ n ih =>
    obtain ⟨b,t,r⟩ := ih
    obtain ⟨k,u,v⟩ := solve p h t
    exact ⟨b-k*(q:Int)^n,-u,by rw [Int.pow_succ];grind⟩

theorem unitSq (p : IsPrime q) (v : ¬(q:Int)∣b) :
    (∃ x : Int, (q:Int)∣a-b*x^2) ↔ Sq q (a*b) := by
  constructor
  · rintro ⟨x,e⟩
    exact ⟨b*x,Zig.viaD (Int.dvd_mul_of_dvd_left (c:=b) e) (by grind)⟩
  rintro ⟨x,e⟩
  obtain ⟨y,t⟩ := solve p v x
  apply Exists.intro y
  apply Zig.remove p v
  have k := congrPow t 2
  exact Zig.viaD (Int.dvd_sub e k) (by grind)
end Local05
