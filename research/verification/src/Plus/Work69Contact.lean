import Plus.Work69Maximal
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

/-- The two cells incident to the oriented elementary edge. -/
def Flanks (p q : Box) (v : V) (d : D) := p.has (A v d) ∧ q.has (B v d)

theorem Flanks.flip (u : Flanks p q v d) : Flanks q p (step v d) (rev d) := by
  rw [Flanks,(atOther v d).1,(atOther v d).2];exact u.symm

theorem Flanks.cut (g : Division h ps) (m : p∈ps) (n : q∈ps)
    (t : p≠q) (f : Flanks p q v d) : cuts h ps v d := by
  refine ⟨⟨below (g.sub m) f.1,below (g.sub n) f.2⟩,?_⟩
  rintro ⟨u,i,l,r⟩
  exact t ((g.one m i f.1 l).trans (g.one i n r f.2))

theorem twoSides (g : Division h ps) (u : cuts h ps v d) :
    ∃p∈ps,∃q∈ps,p≠q ∧ Flanks p q v d := by
  obtain ⟨p,m,l⟩ := g.get u.1.1
  obtain ⟨q,n,r⟩ := g.get u.1.2
  refine ⟨p,m,q,n,?_,l,r⟩
  rintro rfl
  exact u.2 ⟨p,m,l,r⟩

def divider (p q : Box) (v : V) (d : D) := match d with
  | E => p.c=v.y ∧ q.d=v.y
  | N => p.b=v.x ∧ q.a=v.x
  | L => p.f=v.z ∧ q.e=v.z
  | W => p.d=v.y ∧ q.c=v.y
  | S => p.a=v.x ∧ q.b=v.x
  | R => p.e=v.z ∧ q.f=v.z

theorem separates (g : Division h ps) (m : p∈ps) (n : q∈ps)
    (t : p≠q) (f : Flanks p q v d) : divider p q v d := by
  have u : ¬p.has (B v d) := fun b => t (g.one m n b f.2)
  have w : ¬q.has (A v d) := fun a => t (g.one m n f.1 a)
  cases d <;> simp only [Flanks,divider,Box.has,A,B,rev,nxt,V.z] at f u w ⊢ <;> omega

theorem uniqueLine (g : Division h ps) (m : p∈ps) (n : q∈ps)
    (t : p≠q) (f : Flanks p q v d) (l : Flanks p q w i) :
    i=d ∧ (ahead v d w ∨ toward w d v) := by
  have j := separates g m n t f
  have x : i=d := by
    cases i <;> cases d <;> first | rfl | (exfalso;simp only [divider,Flanks,Box.has,A,B,rev,nxt,V.z] at j l;omega)
  subst i
  have r := separates g m n t l
  refine ⟨rfl,?_⟩
  cases v;cases w;cases d <;> simp only [divider,ahead,toward,V.mk.injEq,V.z] at j r ⊢ <;> omega

end Dual69
