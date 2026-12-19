import Plus.Work69Contact
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

theorem noKnot (g : Division (hex s) ps) (m : p∈ps) (n : q∈ps)
    (u : Flanks p q v d) (l : Flanks p q w d) (t : toward v d w) :
    ¬Stop s ps w := by
  have inside : both p w (nxt d) ∧ both p w (nxt (nxt d)) ∧
      both q w (nxt (rev d)) ∧ both q w (nxt (nxt (rev d))) := by
    cases d <;> simp only [toward,V.z,Flanks,both,Box.has,A,B,nxt,rev] at t u l ⊢ <;> omega
  obtain ⟨i,j,k,b⟩ := inside
  have z : Deep (hex s) w := deep3 (d:=d)
    ⟨below (g.sub m) l.1,below (g.sub n) l.2⟩ (g.cap ⟨_,m,i⟩) (g.cap ⟨_,m,j⟩)
  have lim (x : D) (e : cuts (hex s) ps w x) : x=d ∨ x=rev d := by
    have a1 : x≠nxt d := by intro eq;rw [eq] at e;exact e.2 ⟨_,m,i⟩
    have a2 : x≠nxt (nxt d) := by intro eq;rw [eq] at e;exact e.2 ⟨_,m,j⟩
    have a3 : x≠nxt (rev d) := by intro eq;rw [eq] at e;exact e.2 ⟨_,n,k⟩
    have a4 : x≠nxt (nxt (rev d)) := by intro eq;rw [eq] at e;exact e.2 ⟨_,n,b⟩
    cases d <;> cases x <;> simp only [nxt,rev] at a1 a2 a3 a4 ⊢ <;> grind
  rintro (h|⟨x,y,r,a,b,c,f,t,u⟩)
  · exact h z
  have := lim _ a;have := lim _ b;have := lim _ c;grind

def Labeled (p q : Box) (e : Net45.Edge) := Flanks p q e.a e.dir

/-- Two separated segments cannot carry the same ordered pair.
A later beginning would be a new endpoint in a straight interval. -/
theorem uniqueEdge (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps)
    (t : p≠q) (h : e∈c.edges) (b : r∈c.edges)
    (x : Labeled p q e) (y : Labeled p q r) : e=r := by
  obtain ⟨d,l⟩ := uniqueLine a.toDivision m n t x y
  unfold Labeled at y
  rw [d] at y
  rcases l with (eq|l)|l
  · apply (a.placed _ List.mem_cons_self).simple e h r b e.a e.dir
    · exact .inl (.inl ⟨rfl,rfl⟩)
    exact .inl (.inl ⟨eq,d.symm⟩)
  · exact (noKnot a.toDivision m n x y l (maximal a b).2.2).elim
  exact (noKnot a.toDivision m n y x l (maximal a h).2.2).elim

theorem asymmetric (a : Atlas (hex s) ps [c]) (m : p∈ps) (n : q∈ps)
    (t : p≠q) (h : e∈c.edges) (b : r∈c.edges)
    (x : Labeled p q e) (y : Labeled q p r) : False := by
  have d := (uniqueLine a.toDivision m n t x (Flanks.flip y)).1
  have u := (maximal a h).1
  rw [←d] at u;exact (upRev _).mp u (maximal a b).1

end Dual69
