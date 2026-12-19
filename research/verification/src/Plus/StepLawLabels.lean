import Plus.StepLawFibres
open Gaps05
namespace Curve05
set_option maxHeartbeats 1500000
variable {A B x y : Rat} {d f : Int} {c : Code} {P Q : Point A B}

def Label (x : Rat) (d : Int) := x≠0 ∧ ∃ a : Rat, x=(d:Rat)*a^2

theorem Label.pair (u : Label x d) (v : Label y d) : Paired x y := by
  obtain ⟨a,r,h⟩ := u
  obtain ⟨b,t,k⟩ := v
  have e : x*y=((d:Rat)*r*t)^2 := by rw [h,k];grind
  have := prodNZ a b
  exact ⟨_,fun z => by rw [z] at e;grind,e⟩

theorem Label.unit (l : Label x (1*1)) : Square x := by
  obtain ⟨_,a,t⟩ := l
  exact ⟨a,by rw [t];simp only [Int.one_mul,Rat.intCast_one,Rat.one_mul]⟩

structure Tagged (N : Node A B) (c : Code) : Prop where
  fst : Label N.x (c.1*c.2.1)
  snd : Label (N.x+A) (c.1*c.2.2)
  thd : Label (N.x+B) (c.2.1*c.2.2)

inductive Marked {A B : Rat} : Point A B → Code → Prop where
  | zero : Marked .infinity (1,1,1)
  | aff {R : Node A B} {k : Code} : Tagged R k → Marked R.pt k

theorem Tagged.unit (s : Smooth A B) {N : Node A B} (t : Tagged N (1,1,1)) :
    Related N.pt .infinity := by
  obtain ⟨r,h⟩ := halves s t.fst.unit t.snd.unit t.thd.unit
  exact ⟨r,by rw [leftId,h]⟩

theorem Marked.unique (s : Smooth A B) (t : Marked P c) (u : Marked Q c) : Related P Q := by
  cases t with
  | zero =>
    cases u with
    | zero => exact Related.refl _
    | aff k => exact Related.symm s (k.unit s)
  | @aff R k l =>
    cases u with
    | zero => exact l.unit s
    | @aff S _ m =>
      have g : Match R S := ⟨l.fst.pair m.fst,l.snd.pair m.snd,l.thd.pair m.thd⟩
      exact g.related s

theorem Marked.relatedAfter (s : Smooth A B) {U V T : Point A B}
    (a : Marked U c) (b : Marked V c) (e : Related P (plus U T))
    (f : Related Q (plus V T)) : Related P Q :=
  Related.trans s e (Related.trans s (Related.offset s (a.unique s b) T) (Related.symm s f))
end Curve05
