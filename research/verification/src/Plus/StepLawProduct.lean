import Plus.StepLawClasses
import Plus.MissingPower
open Poly Gaps05 Shapes10
namespace Local05
set_option maxHeartbeats 1500000
variable {p q : Nat} {a d e f i j : Int}

theorem bitPower (hp : IsPrime q) (u : Free d) : AtPower q d.natAbs (bit q d) := by
  unfold bit
  split
  next h =>
    obtain ⟨x,k,_,g⟩ := strip hp u
    rw [if_pos h] at g
    refine ⟨x.natAbs,?_,fun z => k (Int.ofNat_dvd_left.mpr z)⟩
    rw [g,Int.natAbs_mul,Nat.pow_one,Nat.mul_comm];rfl
  next h => exact atZero (fun z => h (Int.ofNat_dvd_left.mpr z))

theorem sixPrime (k : Parameters p i j) (h : IsPrime q) :
    AtPower q (6*p) (parity p q) := by
  have u : Free (6*p:Int) := freeEntry k (a:=6) (by decide) 0 0
  have t := bitPower h u
  rw [Int.natAbs_mul,show Int.natAbs 6=6 by decide,Int.natAbs_natCast] at t
  have l : (q:Int)∣6*p ↔ q=2 ∨ q=3 ∨ q=p := by
    constructor
    · intro m
      by_cases r : q=2
      · exact .inl r
      by_cases s : q=3
      · exact .inr (.inl s)
      by_cases v : q=p
      · exact .inr (.inr v)
      have g := AtPower.mul h (atZero (primeOther two h r)) (atZero (primeOther three h s))
      have x := AtPower.mul h g (atZero (primeOther k.prime h v))
      have y : q^1∣2*3*p := by
        rw [Nat.pow_one]
        simpa only [Int.natAbs_mul,Int.natAbs_natCast] using Int.ofNat_dvd_left.mp m
      exact False.elim (by have := x.bound h y;omega)
    rintro (rfl|rfl|rfl)
    · exact ⟨3*p,by grind⟩
    · exact ⟨2*p,by grind⟩
    exact timesPrime _ _
  simpa only [bit,l,parity] using t

theorem parityFromProduct (k : Parameters p i j) (hd : Free d) (he : Free e) (hf : Free f)
    (l : 0<a) (g : d*e*f=6*p*a^2) (h : IsPrime q) : oddAt q d e f=parity p q := by
  obtain ⟨n,w⟩ := powerExists h (show 0<a.natAbs by omega)
  have left := AtPower.mul h (AtPower.mul h (bitPower h hd) (bitPower h he)) (bitPower h hf)
  have right := AtPower.mul h (sixPrime k h) (AtPower.mul h w w)
  have t := congrArg Int.natAbs g
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Nat.pow_two] at t
  rw [t] at left
  have := AtPower.unique h left right
  unfold oddAt
  unfold parity at *
  split <;> split at this <;> omega

theorem solubleIff (k : Parameters p i j) :
    Soluble p i j d e f ↔
    Free d ∧ Free e ∧ Free f ∧ 0<d*e ∧ 0<f ∧
    (∃ b : Int, 0<b ∧ d*e*f=6*p*b^2) ∧ (∀ q, IsPrime q → Projective q d e f i j) := by
  constructor
  · intro s;exact ⟨s.fd,s.fe,s.ff,s.signs,s.last,productClass k s,s.sol⟩
  rintro ⟨hd,he,hf,l,m,⟨a,u,g⟩,v⟩
  exact ⟨hd,he,hf,l,m,fun _ h => parityFromProduct k hd he hf u g h,v⟩
end Local05
