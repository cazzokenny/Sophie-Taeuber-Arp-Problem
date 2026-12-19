import Plus.Work69Inside
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

def beside (p q : Box) (v : V) :=
  ∃d, Flanks p q v d ∨ Flanks q p v d

def Diagonal (p q : Box) (v : V) :=
  p≠q ∧ touch p v ∧ touch q v ∧ ¬beside p q v

theorem reaches (a : touch p v) (b : touch p w) (g : toward v d w)
    (k : p.ok) : p.has (A v d) ∨ p.has (B v d) := by
  cases d <;> simp only [touch,Box.ok,toward,Box.has,V.z,A,B,rev,nxt] at * <;> omega

/-- When the second site is not on a lattice axis, its direction
selects a whole unit triangle at the first site in either polygon. -/
theorem axisOrCell (n : v≠w) :
    (∃d,toward v d w) ∨ (∃d,∀p : Box,touch p v → touch p w → p.has (A v d)) := by
  by_cases h : ∃d,toward v d w
  · exact .inl h
  have f (d : D) : ¬toward v d w := fun t => h ⟨_,t⟩
  have u := f E;have u' := f W;have i := f N;have i' := f S
  have j := f L;have j' := f R
  cases v;cases w
  right
  simp only [toward,V.z,Ne,V.mk.injEq] at n u u' i i' j j'
  rename_i x y a b
  rcases (show (x<a ∧ y<b) ∨ (a<x ∧ y<b ∧ x+y<a+b) ∨
    (a<x ∧ y<b ∧ a+b<x+y) ∨ (a<x ∧ b<y) ∨ (x<a ∧ b<y ∧ a+b<x+y) ∨
    (x<a ∧ b<y ∧ x+y<a+b) by omega) with t|t|t|t|t|t
  · refine ⟨E,?_⟩;simp only [touch,V.z,A,Box.has];intros;omega
  · refine ⟨N,?_⟩;simp only [touch,V.z,A,Box.has];intros;omega
  · refine ⟨L,?_⟩;simp only [touch,V.z,A,Box.has];intros;omega
  · refine ⟨W,?_⟩;simp only [touch,V.z,A,Box.has];intros;omega
  · refine ⟨S,?_⟩;simp only [touch,V.z,A,Box.has];intros;omega
  exact ⟨R,by simp only [touch,V.z,A,Box.has];intros;omega⟩

theorem isolated (g : Division h ps) (m : p∈ps) (n : q∈ps)
    (l : Diagonal p q v) (u : touch p w) (t : touch q w) : v=w := by
  apply Classical.byContradiction;intro ne
  obtain ⟨k,b,e,r⟩ := l
  rcases axisOrCell ne with ⟨d,f⟩|⟨d,f⟩
  · rcases reaches b u f (g.ok _ m) with x|x <;> rcases reaches e t f (g.ok _ n) with y|y
    · exact k (g.one m n x y)
    · exact r ⟨_,.inl ⟨x,y⟩⟩
    · exact r ⟨_,.inr ⟨y,x⟩⟩
    exact k (g.one m n x y)
  exact k (g.one m n (f _ b u) (f _ e t))

theorem unused (g : Division h ps) (m : p∈ps) (n : q∈ps)
    (l : Diagonal p q v) : ¬Neighbors p q := by
  rintro ⟨_,w,d,t⟩
  have eq := isolated g m n l (atEnd d t.1) (atEnd _ t.2)
  subst w
  exact l.2.2.2 ⟨_,.inl t⟩

#print axioms isolated
#print axioms unused

end Dual69
