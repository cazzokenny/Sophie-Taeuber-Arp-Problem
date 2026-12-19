import Plus.StepLawRestore
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1400000
variable {p q : Nat} {a i j : Int} {t : Ticket}

theorem survivingUnit (h : IsPrime q) (l : 4<q) (hp : IsPrime p)
    (r : q≠p) (u : a∈classes) (m n : Nat) : ¬(q:Int)∣attach a m n p := by
  have v : ¬(q:Int)∣(p:Int) := by
    have := hp.1
    intro d
    have le := Int.le_of_dvd (show (0:Int)<p by omega) d
    have y := hp.2 q (by omega) (by omega)
    exact y (Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp d))
  have sm (x : Int) (u : -3≤x) (w : x≤3) (b : x≠0) : ¬(q:Int)∣x :=
    fun e => b (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e (by omega))
  have e : ¬(q:Int)∣a := by
    simp [classes] at u
    rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact sm _ (by decide) (by decide) (by decide)
    · exact sm _ (by decide) (by decide) (by decide)
    · exact sm _ (by decide) (by decide) (by decide)
    · exact unitMul h (a:=2) (b:=3) (sm _ (by decide) (by decide) (by decide))
        (sm _ (by decide) (by decide) (by decide))
    · exact sm _ (by decide) (by decide) (by decide)
    · exact sm _ (by decide) (by decide) (by decide)
    · exact sm _ (by decide) (by decide) (by decide)
    exact unitMul h (a:= -2) (b:=3) (sm _ (by decide) (by decide) (by decide))
      (sm _ (by decide) (by decide) (by decide))
  unfold attach;split
  · exact unitMul h e v
  exact e

theorem goodReduction (k : Parameters p i j) (g : t∈deck) (h : IsPrime q)
    (u : q≠2) (v : q≠3) (w : q≠p) : At q p i j t := by
  have l : 4<q := by
    have s := h.1
    by_cases e : q=4
    · subst q;exact False.elim (h.2 2 (by decide) (by decide) (by decide))
    omega
  have ⟨a,b,c,_⟩ := shape g
  exact outside h l ⟨k.il,k.ir,k.jl,k.jr⟩ (survivingUnit h l k.prime w a _ _)
    (survivingUnit h l k.prime w b _ _) (survivingUnit h l k.prime w c _ _)

theorem allPrimes (k : Parameters p i j) (g : t∈deck) :
    keep (p%24) i j t=true ↔ ∀ q : Nat, IsPrime q → At q p i j t := by
  rw [necessarySufficient k g]
  constructor
  · rintro ⟨a,b,c⟩ q h
    by_cases u : q=2
    · exact u.symm ▸ c
    by_cases v : q=3
    · exact v.symm ▸ b
    by_cases w : q=p
    · subst q;exact a
    exact goodReduction k g h u v w
  exact fun h => ⟨h _ k.prime,h _ three,h _ two⟩
end Local05
