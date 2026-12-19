import Plus.StepPathFees
open Poly Trident
open Contact hiding total
open Fork hiding tip
open Narrow04 (p5)
namespace Path04
set_option maxHeartbeats 4300000
variable {q i : Nat} {a b c d C D U X x y t s : Rat}

theorem Edge.first (r : Edge b C D) (h : IsPrime q) (a : O q D) :
    Small q (C*(2*b-C-2)) :=
  (((small a.sq).sub (small (oneO q))).sub (r.T h)).change (by grind)

theorem Edge.second (r : Edge b C D) (h : IsPrime q) (a : ¬O q D) (v : D≤1) :
    O q (C+D) ∧ Small q (C*(2*b-2*C)) := by
  have s := r.up h v
  have e := Fork.cut h a s
  have fee := r.tipFee
  rw [endArea,if_pos v] at fee
  have y : Small q (D^2-(1-C)^2) :=
    ((localFee h fee).sub (small e.sq)).change (by grind)
  exact ⟨(e.add (oneO _)).change (by grind),(y.sub (r.T h)).change (by grind)⟩

theorem Edge.third (r : Edge b C D) (h : IsPrime q) (a : ¬O q D) (v : ¬D≤1) :
    O q (D+2*C) ∧ Small q (C*(2*b-5*C-2)) := by
  have s := r.down h v
  have e := s.cut h a
  have y : Small q (D^2-(-2*C)^2) := nearSquare (s.change (by grind)) (e.change (by grind))
  exact ⟨e,((y.sub (r.T h)).sub (small (oneO q))).change (by grind)⟩

theorem Edge.cases (r : Edge b C D) (h : IsPrime q) (u : ¬O q C) :
    (O q D ∧ Lead q b C 1 2) ∨
    (¬O q D ∧ D≤1 ∧ O q (C+D) ∧ Lead q b C 2 0) ∨
    (¬O q D ∧ ¬D≤1 ∧ O q (D+2*C) ∧ Lead q b C 5 2) := by
  by_cases a : O q D
  · exact .inl ⟨a,makeLead h u (oneO _) (twoO _) ((r.first h a).change (by grind))⟩
  by_cases d : D≤1
  · obtain ⟨x,y⟩ := r.second h a d
    exact .inr (.inl ⟨a,d,x,makeLead h u (twoO _) (O.zero q) (y.change (by grind))⟩)
  obtain ⟨x,y⟩ := r.third h a d
  exact .inr (.inr ⟨a,d,x,makeLead h u (by simpa using integer q 5) (twoO _) y⟩)


theorem endpoints (r : Edge b C D) (d : D≤1) (a : Second q X b C) (h : IsPrime q) :
    O q (X-C-D) ∧ (O q (C+D) ∨ (q=7 ∧ O q (C+D-(26:Rat)/7))) := by
  by_cases v : O q D
  · by_cases u : O q C
    · exact ⟨((a.regular h u).sub u).sub v,.inl (u.add v)⟩
    obtain ⟨z,l,k⟩ := a.seven h u (r.first h v)
    exact ⟨k.sub v,.inr ⟨z,(l.add v).change (by grind)⟩⟩
  have u : ¬O q C := fun z => v (r.both h z)
  obtain ⟨f,l⟩ := r.second h v d
  exact ⟨((a.two h u l).sub f).change (by grind),.inl f⟩

theorem secondSign (r : Edge b C D) (d : D≤1)
    (l : Link.Fee 10 (X*(X+2-2*b)-1))
    (m : Link.Fee 10 (b^2-X^2-C^2+4*b+3))
    (left : 1≤X) (order : X-1<2-C-D) : False := by
  have localData (q : Nat) (h : IsPrime q) : Second q X b C :=
    ⟨((localFee h l).add (small (oneO _))).change (by grind),
      localFee h m⟩
  have s := r.span
  have a := oneBetween (x:=1+X-C-D) (by grind) (by grind) (fun q h =>
    ((oneO q).add (endpoints r d (localData q h) h).1).change (by grind))
  have k : ¬O 7 (C+D) := by
    intro g
    apply Link.noTiny (x:=C+D-1) (by grind) (by grind)
    intro q h
    rcases (endpoints r d (localData q h) h).2 with f|⟨z,_⟩
    · exact f.sub (oneO _)
    subst q;exact g.sub (oneO _)
  have z := Rat.div_mul_cancel (a:=26) (show (7:Rat)≠0 by grind)
  have w := oneBetween (x:=C+D-26/7+3) (by grind) (by grind) (by
    intro q h
    rcases (endpoints r d (localData q h) h).2 with f|⟨_,f⟩
    · have v : q≠7 := fun e => by subst q;exact k f
      have j : O q ((26:Rat)/7) := unit7 h v ((by simpa using integer q 26 : O q 26).change (by grind))
      exact (f.sub j).add (threeO _)
    exact f.add (threeO _))
  grind

end Path04
