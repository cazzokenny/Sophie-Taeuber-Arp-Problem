import Plus.StepLawHalves
namespace Curve05
set_option maxHeartbeats 1000000
variable {A B : Rat} {P Q R T : Point A B}

theorem dblAdd (s : Smooth A B) (P Q : Point A B) :
    dbl (plus P Q)=plus (dbl P) (dbl Q) := exchange s P Q P Q

theorem dblOpp (s : Smooth A B) (P : Point A B) : dbl (opp P)=opp (dbl P) :=
  (negSum s P P).symm

def Related (P Q : Point A B) : Prop := ∃ W, P=plus Q (dbl W)

namespace Related
theorem refl (P : Point A B) : Related P P := ⟨.infinity,(rightId _).symm⟩

theorem symm (s : Smooth A B) (h : Related P Q) : Related Q P := by
  obtain ⟨W,rfl⟩ := h
  exact ⟨opp W,by rw [dblOpp s,associative s,invSum,rightId]⟩

theorem trans (s : Smooth A B) (h : Related P Q) (k : Related Q R) : Related P R := by
  obtain ⟨W,rfl⟩ := h
  obtain ⟨V,rfl⟩ := k
  exact ⟨plus V W,by rw [dblAdd s,associative s]⟩

theorem offset (s : Smooth A B) (h : Related P Q) (T : Point A B) :
    Related (plus P T) (plus Q T) := by
  obtain ⟨W,rfl⟩ := h
  exact ⟨W,by rw [associative s,commute s (dbl W),associative s]⟩

theorem negative (s : Smooth A B) (P : Point A B) : Related P (opp P) :=
  ⟨P,by unfold dbl;rw [←associative s,commute s (opp P),invSum,leftId]⟩

theorem viaSum (s : Smooth A B) (k : ∃ W, plus P Q=dbl W) : Related P Q := by
  obtain ⟨W,h⟩ := k
  have e : Related P (opp Q) := ⟨W,by rw [←h,commute s P Q,←associative s,
    commute s (opp Q),invSum,leftId]⟩
  exact trans s e (symm s (negative s Q))

theorem viaDifference (s : Smooth A B) :
    Related P Q ↔ ∃ W, plus P (opp Q)=dbl W := by
  constructor
  · rintro ⟨W,rfl⟩
    exact ⟨W,undoSum s _ _⟩
  intro h
  exact trans s (viaSum s h) (symm s (negative s Q))
end Related

def cosets (s : Smooth A B) : Setoid (Point A B) where
  r := Related
  iseqv := ⟨Related.refl,Related.symm s,Related.trans s⟩

abbrev ModTwo (s : Smooth A B) := Quotient (cosets s)
def proj (s : Smooth A B) (P : Point A B) : ModTwo s := Quotient.mk _ P

theorem projEq (s : Smooth A B) : proj s P=proj s Q ↔ Related P Q :=
  ⟨Quotient.exact,fun h => Quotient.sound (s:=cosets s) (a:=P) (b:=Q) h⟩

theorem projOnto (s : Smooth A B) (q : ModTwo s) : ∃ P, proj s P=q := by
  induction q using Quotient.ind with
  | _ P => exact ⟨P,rfl⟩
end Curve05
