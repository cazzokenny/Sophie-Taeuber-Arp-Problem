import Plus.StepLawExclude
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1450000
variable {p q : Nat} {a b d i j : Int}

theorem strip (h : IsPrime q) (f : Free d) :
    ∃ a : Int, ¬(q:Int)∣a ∧ a∣d ∧ d=if (q:Int)∣d then a*q else a := by
  by_cases u : (q:Int)∣d
  · simp only [if_pos u]
    obtain ⟨c,rfl⟩ := u
    refine ⟨c,?_,Int.dvd_mul_left _ _,Int.mul_comm _ _⟩
    rintro ⟨m,rfl⟩;exact f _ h ⟨m,by grind⟩
  exact ⟨d,u,Int.dvd_refl _,by rw [if_neg u]⟩

theorem smallerFree (h : Free d) (u : a∣d) : Free a :=
  fun q k v => h q k (Int.dvd_trans v u)

theorem six (f : Free a) (u : ∀ q : Nat, IsPrime q → (q:Int)∣a → q=2 ∨ q=3) :
    a∈classes := by
  obtain ⟨b,v,w,e⟩ := strip two f
  obtain ⟨c,z,y,t⟩ := strip three (smallerFree f w)
  have r : c.natAbs≤1 := by
    apply Nat.le_of_not_lt
    intro h
    obtain ⟨q,m,n⟩ := primeFactor h
    have s := Int.ofNat_dvd_left.mpr n
    rcases u _ m (Int.dvd_trans s (Int.dvd_trans y w)) with rfl|rfl
    · exact v (Int.dvd_trans s y)
    exact z s
  have l : c≠0 := fun h => z (h.symm ▸ Int.dvd_zero _)
  simp [classes]
  split at e <;> split at t <;> omega

theorem normalize (hp : IsPrime p) (f : Free d) (h : Supported p d) :
    ∃ a∈classes, d=if (p:Int)∣d then a*p else a := by
  obtain ⟨a,u,v,w⟩ := strip hp f
  refine ⟨a,six (smallerFree f v) ?_,w⟩
  intro q k z
  by_cases e : q=p
  · subst q;exact False.elim (u z)
  by_cases r : q=2 ∨ q=3
  · exact r
  exact False.elim (h _ k ⟨fun x => r (.inl x),fun x => r (.inr x),e⟩ (Int.dvd_trans z v))

theorem unitBit (hp : IsPrime q) (h : ¬(q:Int)∣(p:Int)) (m n : Nat) :
    bit q (attach a m n p)=bit q a := by
  have u : (q:Int)∣a*p ↔ (q:Int)∣a := by
    rw [Int.mul_comm]
    exact ⟨Zig.remove hp h,fun v => Int.dvd_mul_of_dvd_right v⟩
  unfold attach bit;split
  · simp only [u]
  rfl

theorem preserveParity (hp : IsPrime q) (h : ¬(q:Int)∣(p:Int)) (t : Ticket) :
    oddAt q (t.d p) (t.e p) (t.f p)=oddAt q t.a t.b t.c := by
  simp only [oddAt,Ticket.d,Ticket.e,Ticket.f,unitBit hp h]
end Local05
