import Plus.CubicPeel
open Poly Peel
namespace Three
set_option maxHeartbeats 2400000
variable {m p : Nat} {a b x y u v A : Rat}
def Either (a b x y : Rat) := a=x ∧ b=y ∨ a=y ∧ b=x
def Arm (m p : Nat) (a b : Rat) :=
  ∃ w : Rat, w*p=3*m ∧
  (Either a b (E m) (w*O m) ∨ Either a b (w*E m) (O m))

theorem lengths (h : Counts m p) (arm : Arm m p a b) :
    a*b*p=9 ∧ (a=D m ∨ b=D m ∨ a*p=3*m*D m ∨ b*p=3*m*D m) := by
  obtain ⟨w,t,g⟩ := arm
  have := h.upper;have := h.min
  obtain ⟨e,l⟩ := products m (by omega)
  have z : w*O m*E m*p=9 := by
    calc
      _ = (w*p)*(E m*O m) := by grind
      _ = 3*(E m*O m*m) := by rw [t];grind
      _ = 9 := by rw [l];decide +kernel
  rcases g with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  all_goals grind

theorem ratios (h : Counts m p) (arm : Arm m p a b) (hx : 0<a) (hy : 0<b) :
    ∃ R, (R=first m p ∨ R=second m p) ∧ (R*b=a ∨ R*a=b) := by
  have l := h.min
  have pp := Rat.natCast_pos.mpr (show 0<p by omega)
  obtain ⟨z,g⟩ := lengths h arm
  have q : ∀ i j : Rat, i*j*p=9 → 0<i → 0<j → i=D m →
      first m p*j=i ∨ first m p*i=j := by
    intro i j t k _ e
    unfold first
    split
    · right
      have u := Rat.mul_pos pp (Rat.mul_pos k k)
      have d := Rat.div_mul_cancel (a:=9) (show p*(D m)^2≠0 by rw [←e];grind)
      apply canc k;apply canc pp
      rw [←e] at d;grind
    left
    have d := Rat.div_mul_cancel (a:=p*(D m)^2) (show (9:Rat)≠0 by decide)
    apply canc (show (0:Rat)<9 by decide)
    calc
      _ = (p*(D m)^2/9*9)*j := by grind
      _ = _ := by rw [d,←e];grind
  have r : ∀ i j : Rat, i*j*p=9 → i*p=3*m*D m → second m p*j=i := by
    intro i j t e
    have u : 9*second m p=(i^2)*p := by
      apply canc pp
      unfold second
      rw [Rat.mul_assoc 9,Rat.div_mul_cancel (by grind)]
      have := congrArg (fun v : Rat => v^2) e;dsimp only at this;grind
    apply canc (show (0:Rat)<9 by decide)
    calc
      _ = (9*second m p)*j := by grind
      _ = i*(i*j*p) := by rw [u];grind
      _ = _ := by rw [t]
  have w : b*a*p=9 := by grind
  rcases g with g|g|g|g
  · exact ⟨_,.inl rfl,q a b z hx hy g⟩
  · exact ⟨_,.inl rfl,(q b a w hy hx g).symm⟩
  · exact ⟨_,.inr rfl,.inl (r a b z g)⟩
  exact ⟨_,.inr rfl,.inr (r b a w g)⟩

theorem alternating (hp : IsPrime p) (lo : 11≤p) (arm : Arm (p/3) p a b) :
    ¬Left a b u v A := by
  intro f
  obtain ⟨_,t,e⟩ := ratios (counts hp lo) arm f.width f.height
  exact noJunction hp lo f t e
#print axioms alternating
end Three
