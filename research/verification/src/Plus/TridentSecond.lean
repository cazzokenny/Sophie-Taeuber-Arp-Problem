import Plus.TridentSeven
open Poly Contact Fork
namespace Trident
set_option maxHeartbeats 2200000
variable {p q : Nat} {X b C D : Rat}

theorem offsets (r : Right p b C D) (d : D≤1) (a : Second q X b C) (h : IsPrime q) :
    O q (X-C-D) ∧ (O q (C+D) ∨ (q=7 ∧ O q (C+D-(26:Rat)/7))) := by
  by_cases v : O q D
  · by_cases u : O q C
    · exact ⟨((a.regular h u).sub u).sub v,.inl (u.add v)⟩
    obtain ⟨z,l,k⟩ := a.seven h u (r.first h v)
    exact ⟨k.sub v,.inr ⟨z,(l.add v).change (by grind)⟩⟩
  have u : ¬O q C := fun z => v (r.both h z)
  obtain ⟨f,l⟩ := r.second h v d
  exact ⟨((a.two h u l).sub f).change (by grind),.inl f⟩

theorem caseII (r : Right p b C D) (d : D≤1)
    (l : Link.Fee p (X*(X+2-2*b)-1))
    (m : Link.Fee p (b^2-X^2-C^2+4*b+3))
    (left : 1≤X) (order : X-1<2-C-D) : False := by
  have localData (q : Nat) (h : IsPrime q) : Second q X b C :=
    ⟨((localize r.prime r.large h l).add (small (oneO _))).change (by grind),
      localize r.prime r.large h m⟩
  have s := r.span
  have a := oneBetween (x:=1+X-C-D) (by grind) (by grind) (fun q h =>
    ((oneO q).add (offsets r d (localData q h) h).1).change (by grind))
  have k : ¬O 7 (C+D) := by
    intro g
    apply Link.noTiny (x:=C+D-1) (by grind) (by grind)
    intro q h
    rcases (offsets r d (localData q h) h).2 with f|⟨z,_⟩
    · exact f.sub (oneO _)
    subst q;exact g.sub (oneO _)
  have z := Rat.div_mul_cancel (a:=26) (show (7:Rat)≠0 by grind)
  have w := oneBetween (x:=C+D-26/7+3) (by grind) (by grind) (by
    intro q h
    rcases (offsets r d (localData q h) h).2 with f|⟨_,f⟩
    · have v : q≠7 := fun e => by subst q;exact k f
      have j : O q ((26:Rat)/7) := unit7 h v ((by simpa using integer q 26 : O q 26).change (by grind))
      exact (f.sub j).add (threeO _)
    exact f.add (threeO _))
  grind
end Trident
