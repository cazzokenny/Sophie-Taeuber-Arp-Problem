import Plus.StepLawOrder
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1600000
variable {p q : Nat} {d e f i j : Int}

def Free (d : Int) := ∀ q : Nat, IsPrime q → ¬(q:Int)^2∣d
def outsideS (p q : Nat) := q≠2 ∧ q≠3 ∧ q≠p
def Supported (p : Nat) (d : Int) := ∀ q, IsPrime q → outsideS p q → ¬(q:Int)∣d
def parity (p q : Nat) : Nat := if q=2 ∨ q=3 ∨ q=p then 1 else 0

/-- No finite support restriction or bounds on the three signed integers. -/
structure Soluble (p : Nat) (i j d e f : Int) : Prop where
  fd : Free d
  fe : Free e
  ff : Free f
  signs : 0<d*e
  last : 0<f
  prod : ∀ q, IsPrime q → oddAt q d e f=parity p q
  sol : ∀ q, IsPrime q → Projective q d e f i j

theorem twoDivisors (h : oddAt q d e f=0)
    (g : (q:Int)∣d ∨ (q:Int)∣e ∨ (q:Int)∣f) :
    (((q:Int)∣d ∧ (q:Int)∣e) ∨ ((q:Int)∣d ∧ (q:Int)∣f) ∨ ((q:Int)∣e ∧ (q:Int)∣f)) ∧
    ¬((q:Int)∣d ∧ (q:Int)∣e ∧ (q:Int)∣f) := by
  unfold oddAt bit at h
  split at h <;> split at h <;> split at h <;> first | contradiction | simp_all

theorem noFactors (k : Parameters p i j) (s : Soluble p i j d e f)
    (h : IsPrime q) (r : outsideS p q) : ¬((q:Int)∣d ∨ (q:Int)∣e ∨ (q:Int)∣f) := by
  intro g
  have a := s.prod q h
  rw [parity,if_neg (by unfold outsideS at r;omega)] at a
  obtain ⟨z,u⟩ := twoDivisors a g
  have m : Branch q d e f := ⟨g,s.fd _ h,s.fe _ h,s.ff _ h⟩
  rcases (charts h m).mp (s.sol q h) with ⟨l,b,c,_⟩|v
  · exact u ⟨l,b,c⟩
  have ql := h.1
  have big : 4<q := by
    by_cases b : q=4
    · subst q;exact False.elim (h.2 2 (by decide) (by decide) (by decide))
    unfold outsideS at r;omega
  obtain ⟨X,x,y,t,l,b,c⟩ := v 1
  rw [Int.pow_one] at l b c
  have := k.il;have := k.ir;have := k.jl;have := k.jr
  rcases z with ⟨v,w⟩|⟨v,w⟩|⟨v,w⟩
  · exact smallUnit (q:=q) (a:=i) (by omega) (by omega)
      (Zig.viaD (Int.dvd_sub (vanishes w b) (vanishes v l)) (by grind))
  · exact smallUnit (q:=q) (a:=i+j) (by omega) (by omega)
      (Zig.viaD (Int.dvd_sub (vanishes w c) (vanishes v l)) (by grind))
  exact smallUnit (q:=q) (a:=j) (by omega) (by omega)
    (Zig.viaD (Int.dvd_sub (vanishes w c) (vanishes v b)) (by grind))

theorem supported (k : Parameters p i j) (s : Soluble p i j d e f) :
    Supported p d ∧ Supported p e ∧ Supported p f :=
  ⟨fun _ h r a => noFactors k s h r (.inl a),fun _ h r a => noFactors k s h r (.inr (.inl a)),
   fun _ h r a => noFactors k s h r (.inr (.inr a))⟩
end Local05
