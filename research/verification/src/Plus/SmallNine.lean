import Plus.SmallRhombus
open Poly Junction Peel
namespace Few
set_option maxHeartbeats 1500000
variable {p q r : Box} {s : Int} {k : Nat} {ps : List Box}

theorem noArm9 (a : Part s 9 p ps) (z : 0<s) (h : Cong (tile s s 0) p) : False := by
  have g := a.armLength (i:=3) z (by grind) h
  apply noThree s
  apply (transport h).mpr
  match ps with
  | [x,y,t] =>
    have valid (u) (l : u∈[x,y,t]) : Good s u := by
      have := a.areas u l
      unfold weight at this
      exact ⟨a.ok u l,by grind⟩
    have l := a.unique
    simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil] at l
    exact ⟨x,y,t,z,valid _ (by simp),valid _ (by simp),valid _ (by simp),
       by grind,by grind,fun e => by have := e.symm;grind,a.cover⟩
  | [] => simp at g
  | [_] => simp at g
  | [_,_] => simp at g
  | _::_::_::_::_ => simp at g

theorem noY {a b c : List Box} {x y : Int}
    (P : Part s k p a) (Q : Part s k q b) (R : Part s k r c)
    (ab : Apart a b) (bc : Apart b c) (ca : Apart c a)
    (pos : 0<s) (l : 0<k) (small : k≤9)
    (h : inside s x y) (e : sectors s x y p q r ∨ inverted s x y p q r) : False := by
  obtain ⟨rfl,v⟩ := fullYLimit P Q R ab bc ca pos l small h e
  rcases v with u|u|u
  · exact noArm9 P pos u.1
  · exact noArm9 Q pos u.1
  exact noArm9 R pos u.1

theorem noChord9 (d : Axis) {t : Int} (a : Part s 9 p ps) (l : 0≤t) (u : t<s)
    (e : ∀ q, p.has q ↔ (hex s).has q ∧ t≤test d q) : False := by
  have := (Few.centralLine d (by decide) (by decide) l u a.eq e).2
  omega
#print axioms noY
#print axioms noChord9
end Few
