import Plus.More67Denominator
import Plus.More67Path
namespace More67
open Count15 Narrow
set_option maxHeartbeats 1700000
variable {k h t a b i j : Nat}

def FreeY (k h t : Nat) :=
  ∀ i j : Nat, 0<i → 0<j → i+j≤k →
  ¬Root (Yeq (24*(num k h t:Int)^2) (prime*(den h t:Int)^2) i j)

def earlyCheck (k h t a b : Nat) : Bool :=
  Nat.blt 0 b && (num k h t*b==a*den h t) && Nat.ble (2*t) h &&
  Nat.blt h k && Nat.ble k 1700000

theorem clearY (numc : earlyCheck k h t a b=true) (no : ¬Necessary k a b) : FreeY k h t := by
  simp only [earlyCheck,Bool.and_eq_true,Nat.blt_eq,beq_iff_eq,Nat.ble_eq] at numc
  obtain ⟨⟨⟨⟨p,e⟩,l⟩,g⟩,cap⟩ := numc
  intro i j x y w r
  have kp : 0<k := by omega
  have pos := numPos kp l
  have un := numUnit kp (by unfold prime;omega) g l
  obtain ⟨u,v,D,E,R⟩ := toFull pos (denPos l)
    (Nat.mul_le_mul_left _ (fallLe _ _)) cap x y w r
  exact no ((R.transfer pos e).necessary p (R.unit un cap) cap)

theorem initialY (start : h<k) (cap : k≤1700000) (l : t<2) (z : 2*t≤h) : FreeY k h t := by
  intro i j x y w r
  have kp : 0<k := by omega
  have m := numUnit kp (by unfold prime;omega) start z
  have n : ¬prime∣den h t := fallFree prime_ok (fun i g =>
    smaller (by omega) (by unfold prime;omega))
  have p := numPos kp z
  have q := denPos z
  have f : UnitPair prime ((num k h t:Int),(den h t:Int)) :=
    ⟨by dsimp;omega,by dsimp;omega,fun a => m (Int.ofNat_dvd.mp a),fun a => n (Int.ofNat_dvd.mp a)⟩
  obtain ⟨_,_,_,_,_,_,_,s⟩ := early prime_ok (by decide) f (by omega : 0<(j:Int))
    (by unfold prime;omega) r
  have v : num k h t ≤ 1700000^2 := by
    unfold num
    rw [Nat.pow_two]
    apply Nat.mul_le_mul cap
    rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> simp [fall] <;> omega
  have a := Nat.pow_le_pow_left v 2
  rw [←Int.natCast_pow (num k h t),←Int.natCast_pow prime] at s
  unfold prime at s;omega

def firstEight (k h : Nat) := ∀t,2*t≤h → t<8 → FreeY k h t

theorem assemble {k h : Nat} (small : h<k) (cap : k≤1700000)
    (s₂ : FreeY k h 2) (s₃ : FreeY k h 3) (s₄ : FreeY k h 4)
    (s₅ : FreeY k h 5) (s₆ : FreeY k h 6) (s₇ : FreeY k h 7) :
    firstEight k h := by
  intro t z l
  rcases (show t<2 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 ∨ t=7 by omega)
    with m|rfl|rfl|rfl|rfl|rfl|rfl
  · exact initialY small cap m z
  · exact s₂
  · exact s₃
  · exact s₄
  · exact s₅
  · exact s₆
  exact s₇
end More67
