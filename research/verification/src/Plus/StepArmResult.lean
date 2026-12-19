import Plus.StepArmForkCut
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


open Net45
variable {ps qs : List Box} {cs : List Graph}

def Residue (s : Int) (k n : Nat) :=
  ∃ w h xs, (if n=4 then Fourth s k w h else k=17 ∧ 17*w=15*s ∧ h=s) ∧
    Part s k (tile w h 0) xs ∧ xs.length=n ∧ ¬Side xs w h ∧ ¬Slant xs w h ∧ ¬Fork xs w h

theorem Fourth.widths (d : Fourth s k w h) : Width s k w ∧ Width s k h := by
  rcases d with ⟨e,t,u⟩|⟨rfl,t,u⟩
  · exact ⟨.inl ⟨4,by omega,.inr (by norm_cast)⟩,.inl ⟨1,by omega,.inl u⟩⟩
  exact ⟨.inl ⟨5,by decide,.inr (by norm_cast)⟩,.inr ⟨rfl,u⟩⟩

theorem residual (hp : IsPrime k) (l : 11≤k) (z : 0<s) (d : FixedFour s k) :
    Residue s k 4 := by
  obtain ⟨w,h,xs,u,g,e,a⟩ := d
  have t := u.widths
  exact ⟨w,h,xs,by simpa using u,g,e,a,(u.rigid z).noSlant hp l z g e,
    noFork hp l z t.1 t.2 g⟩

theorem five (z : 0<s) (u : Two s 17 ps 5) : Residue s 17 4 ∨ Residue s 17 5 := by
  obtain ⟨w,_,m,p,_,us,_,_,_,b,_,_,f,_,v,_⟩ := u
  have bar : Bar s 17 5 w s := (packedIff f).mpr ⟨us,b,v⟩
  obtain ⟨xs,G,E⟩ := bar
  have y : 17*w=15*s := by norm_cast at m
  by_cases a : Side xs w s
  · exact .inl (residual p17 (by decide) z (fifthChild z y G E a))
  have W : Width s 17 w := .inl ⟨5,by decide,.inr (by norm_cast)⟩
  have H : Width s 17 s := .inl ⟨5,by decide,.inl rfl⟩
  exact .inr ⟨w,s,xs,by simp [y],G,E,a,(fifthRigid y z).noSlant p17 (by decide) z G E,
    noFork p17 (by decide) z W H G⟩

theorem thirteenY (g : Dissection s 13 ps) (y : ContainsY s ps) : Residue s 13 4 := by
  obtain ⟨i,u,v,j⟩ := arms p13 (by decide) g y
  rw [show i=4 by omega] at j
  exact residual p13 (by decide) g.side (fixedOfTwo g.side (.inl rfl) j)

theorem seventeenY (g : Dissection s 17 ps) (y : ContainsY s ps) :
    Residue s 17 4 ∨ Residue s 17 5 := by
  obtain ⟨i,u,v,j⟩ := arms p17 (by decide) g y
  rcases (show i=4 ∨ i=5 by omega) with rfl|rfl
  · exact .inl (residual p17 (by decide) g.side (fixedOfTwo g.side (.inr rfl) j))
  exact five g.side j

/-- Additional reductions for Study 04, item 04.02. -/
theorem study04 (g : Dissection s 13 ps)
    (b : Division (hex s) qs) (j : Joins ps qs) (a : Drawing s qs cs)
    (l : 2≤qs.length) (f : qs.length≤5) :
    Residue s 13 4 ∨ (qs.length=5 ∧ ∃c,cs=[c] ∧ Cycle4 c) :=
  (smallPrimeCases (.inr (.inl rfl)) (Join20.equalOfPerfect g) b j a l f).imp_left (thirteenY g)

/-- Study 05, item 05.18. The small parents and the cycle remain to exclude. -/
theorem study05 (g : Dissection s 17 ps)
    (b : Division (hex s) qs) (j : Joins ps qs) (a : Drawing s qs cs)
    (l : 2≤qs.length) (f : qs.length≤5) :
    (Residue s 17 4 ∨ Residue s 17 5) ∨ (qs.length=5 ∧ ∃c,cs=[c] ∧ Cycle4 c) :=
  (smallPrimeCases (.inr (.inr rfl)) (Join20.equalOfPerfect g) b j a l f).imp_left (seventeenY g)
#print axioms noElevenY
#print axioms study04
#print axioms study05

end Arm05
