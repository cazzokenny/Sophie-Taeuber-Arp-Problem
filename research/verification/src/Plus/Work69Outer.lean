import Plus.Work69RimCount
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

theorem Outer.rot (t : Outer s p) : Outer s (turn p) := by
  obtain ⟨_,_,h⟩ := t
  exact ⟨_,_,h.spin⟩

theorem rotateBack (t : ¬Outer s p) : ¬Outer s (turn p) := by
  intro h
  exact t (by simpa only [turn,Int.neg_neg] using h.rot.rot.rot.rot.rot)

theorem alongBottom (ok : p.ok) (sub : Under p (hex s)) (h : ¬Outer s p)
    (l : p.c= -s) : p.b=s := by
  have x : ¬Launch s p ⟨p.b,p.c⟩ N := fun t => h ⟨_,_,t⟩
  have y : ¬Launch s p ⟨p.b,p.c⟩ L := fun t => h ⟨_,_,t⟩
  simp only [Launch,sideAt,Deep,both,Under,hex,A,B,rev,nxt,Box.has,Box.ok,V.z] at x y ok sub
  omega

def Core (s : Int) (p : Box) :=
  -s<p.a ∧ p.b<s ∧ -s<p.c ∧ p.d<s ∧ -s<p.e ∧ p.f<s

theorem internal (ok : p.ok) (u : Under p (hex s)) (h : ¬Outer s p) (ne : p≠hex s) :
    Core s p := by
  let K (p : Box) := p.ok ∧ Under p (hex s) ∧ ¬Outer s p
  have r {p : Box} (g : K p) : K (turn p) :=
    ⟨turnOk g.1,by simpa [hex,turn] using spinUnder g.2.1,rotateBack g.2.2⟩
  have f {p : Box} (g : K p) := alongBottom g.1 g.2.1 g.2.2
  have g : K p := ⟨ok,u,h⟩
  have a := f g;have b := f (r g);have c := f (r (r g))
  have d := f (r (r (r g)));have e := f (r (r (r (r g))))
  have j := f (r (r (r (r (r g)))))
  cases p
  simp only [Core,turn,Ne,Box.mk.injEq,Under,hex] at a b c d e j u ne ⊢
  omega

theorem Core.inner (f : Core s p) : Inner s p := by
  intro v d t
  cases d <;> simp only [Core,hex,sideAt,Box.has,A,B,rev,nxt] at f t ⊢ <;> omega

theorem Core.no (h : Core s p) : ¬Outer s p := by
  rintro ⟨v,d,u⟩
  have t := atEnd d u.2.2.1
  apply u.1
  simp only [Deep,Core,hex,touch] at h t ⊢;omega

theorem proper (g : Dissection s k ps) (m : p∈ps) : p≠hex s := by
  intro eq
  have t := g.areas _ m
  rw [count_area _ (g.valid _ m),eq] at t
  simp only [hex,Box.area] at t
  have x := g.nontrivial
  have y := Int.mul_pos g.side g.side
  have z := Int.mul_le_mul_of_nonneg_right (by omega : (2:Int)≤k) (Int.le_of_lt y)
  grind

theorem outsideIff (g : Dissection s k ps) (m : p∈ps) :
    ¬Outer s p ↔ Core s p :=
  ⟨fun t => internal (g.valid _ m) ((inputGrid (Join20.equalOfPerfect g)).1.sub m) t
    (proper g m),Core.no⟩

end Dual69
