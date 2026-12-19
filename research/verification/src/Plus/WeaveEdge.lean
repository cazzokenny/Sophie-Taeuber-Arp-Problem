import Plus.WeaveRun
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Weave
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}

def MaxEdge (s : Int) (ps : List Box) (e : Net45.Edge) :=
  Up e.dir ∧ Span s ps e.a e.dir e.b

theorem upRev (d : D) : Up (rev d) ↔ ¬Up d := by cases d <;> simp [Up,rev]

theorem MaxEdge.valid (a : MaxEdge s ps e) : e.valid := ⟨a.1,a.2.1.1.dir⟩

theorem MaxEdge.mid (a : MaxEdge s ps e) (i : e.mid v) :
    ¬Stop s ps v := a.2.1.1.quiet _ i.1 i.2

theorem MaxEdge.front (g : Division (hex s) ps) (a : MaxEdge s ps e)
    (h : e.onRay v d) :
    (d=e.dir ∧ Tail s ps v d e.b) ∨ (d=rev e.dir ∧ Tail s ps v d e.a) := by
  have f := a.2.flip g
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨i,rfl|rfl⟩
  · exact .inl ⟨rfl,a.2.1⟩
  · exact .inr ⟨rfl,f.1⟩
  · exact .inl ⟨rfl,a.2.1.suffix (.inr i.1) i.2⟩
  exact .inr ⟨rfl,f.1.suffix (.inr (backward i.2)) (backward i.1)⟩

theorem MaxEdge.cut (g : Division (hex s) ps) (a : MaxEdge s ps e)
    (h : e.onRay v d) : cuts (hex s) ps v d := by
  rcases a.front g h with ⟨_,t⟩|⟨_,t⟩ <;> exact t.1.start

theorem MaxEdge.forward (g : Division (hex s) ps) (a : MaxEdge s ps e)
    (h : e.onRay v d) (o : Up d) : d=e.dir ∧ Tail s ps v d e.b := by
  rcases a.front g h with t|⟨rfl,_⟩
  · exact t
  exact ((upRev _).mp o a.1).elim

theorem MaxEdge.aft (g : Division (hex s) ps) (a : MaxEdge s ps e)
    (h : e.onRay v d) (o : ¬Up d) : d=rev e.dir ∧ Tail s ps v d e.a := by
  rcases a.front g h with ⟨rfl,_⟩|t
  · exact (o a.1).elim
  exact t

theorem sameUp (g : Division (hex s) ps) (a : MaxEdge s ps e) (b : MaxEdge s ps r)
    (h : e.onRay v d) (j : r.onRay v d) (o : Up d) : e=r := by
  obtain ⟨d1,t⟩ := a.forward g h o
  obtain ⟨d2,w⟩ := b.forward g j o
  have f := (a.aft g (symRay a.valid h) (fun k => (upRev _).mp k o)).2
  have z := (b.aft g (symRay b.valid j) (fun k => (upRev _).mp k o)).2
  have x := t.unique w;have y := f.unique z
  cases e;cases r;simp only [Net45.Edge.mk.injEq] at *;grind

theorem sameRay (g : Division (hex s) ps) (a : MaxEdge s ps e) (b : MaxEdge s ps r)
    (h : e.onRay v d) (j : r.onRay v d) : e=r := by
  by_cases u : Up d
  · exact sameUp g a b h j u
  exact sameUp g a b (symRay a.valid h) (symRay b.valid j) ((upRev _).mpr u)

theorem sameInner (g : Division (hex s) ps) (a : MaxEdge s ps e) (b : MaxEdge s ps r)
    (h : e.mid v) (j : r.onRay v d) : e=r := by
  have k : e.onRay v e.dir := .inr ⟨h,.inl rfl⟩
  exact sameRay g a b (.inr ⟨h,onlyDir g (a.mid h) (a.cut g k) (b.cut g j)⟩) j

theorem coverRay (g : Division (hex s) ps) (a : cuts (hex s) ps v d) :
    ∃e,MaxEdge s ps e ∧ e.onRay v d := by
  obtain ⟨x,y,t,h,u⟩ := extendBoth g a
  by_cases j : Up d
  · refine ⟨⟨x,y,d⟩,⟨j,t⟩,?_⟩
    rcases h with rfl|h
    · exact .inl (.inl ⟨rfl,rfl⟩)
    exact .inr ⟨⟨h,u⟩,.inl rfl⟩
  refine ⟨⟨y,x,rev d⟩,⟨(upRev d).mpr j,t.flip g⟩,?_⟩
  rcases h with rfl|h
  · exact .inl (.inr ⟨rfl,(flipDir d).symm⟩)
  exact .inr ⟨⟨backward u,backward h⟩,.inr (flipDir d).symm⟩

#print axioms sameRay
#print axioms coverRay

end Weave
