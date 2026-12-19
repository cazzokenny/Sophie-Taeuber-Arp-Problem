import Poly.Geometry
namespace Shapes10
open Poly
set_option maxHeartbeats 1200000
variable {p q : Box}

/-- Vanishing of at least one of the six actual side lengths. -/
def Absent (p : Box) :=
  p.e=p.a+p.c ∨ p.e=p.a+p.d ∨ p.e=p.b+p.c ∨
  p.f=p.b+p.d ∨ p.f=p.b+p.c ∨ p.f=p.a+p.d
instance (p : Box) : Decidable (Absent p) := by unfold Absent;infer_instance

def Corner (p : Box) := p.e=p.a+p.c
def Short (p : Box) := p.b-p.a≤p.d-p.c
def Frame (m n x : Nat) : Box := ⟨0,m,0,n,0,(m:Int)+n-x⟩

theorem cornerForm (h : p.ok) (g : Absent p) :
    ∃ q, Cong p q ∧ q.ok ∧ q.area=p.area ∧ Corner q := by
  have step (q : Box) (a : q.ok) : (turn q).ok ∧ (turn q).area=q.area := by
    constructor
    · simp only [Box.ok,turn] at *;omega
    simp only [Box.area,turn];grind
  have w : Corner p ∨ Corner (turn p) ∨ Corner (turn (turn p)) ∨
      Corner (turn (turn (turn p))) ∨ Corner (turn (turn (turn (turn p)))) ∨
      Corner (turn (turn (turn (turn (turn p))))) := by
    simp only [Absent,Corner,turn] at g ⊢;omega
  have r (q : Box) (e : Cong p q ∧ q.ok ∧ q.area=p.area) :
      Cong p (turn q) ∧ (turn q).ok ∧ (turn q).area=p.area :=
    ⟨e.1.trans (.turn q),(step q e.2.1).1,(step q e.2.1).2.trans e.2.2⟩
  have a := r p ⟨.refl _,h,rfl⟩
  have b := r _ a
  have c := r _ b
  have d := r _ c
  have f := r _ d
  rcases w with w|w|w|w|w|w
  · exact ⟨p,.refl _,h,rfl,w⟩
  · exact ⟨_,a.1,a.2.1,a.2.2,w⟩
  · exact ⟨_,b.1,b.2.1,b.2.2,w⟩
  · exact ⟨_,c.1,c.2.1,c.2.2,w⟩
  · exact ⟨_,d.1,d.2.1,d.2.2,w⟩
  · exact ⟨_,f.1,f.2.1,f.2.2,w⟩

theorem shortForm (h : p.ok) (g : Absent p) :
    ∃ q, Cong p q ∧ q.ok ∧ q.area=p.area ∧ Corner q ∧ Short q := by
  obtain ⟨q,c,t,u,y⟩ := cornerForm h g
  by_cases f : Short q
  · exact ⟨q,c,t,u,y,f⟩
  refine ⟨mirror q,c.trans (.mirror _),?_,?_,?_,?_⟩
  · simp only [mirror,Box.ok] at t ⊢;omega
  · rw [←u];simp only [Box.area,mirror];grind
  · simp only [Corner,mirror] at y ⊢;omega
  · simp only [Short,mirror] at f ⊢;omega

theorem normal (h : p.ok) (g : Absent p) :
    ∃ m n x : Nat, 0<m ∧ x≤m ∧ m≤n ∧ Cong p (Frame m n x) ∧
      p.area+(x:Int)^2=2*m*(n:Int) := by
  obtain ⟨q,c,t,u,y,w⟩ := shortForm h g
  unfold Box.ok at t
  unfold Corner at y
  unfold Short at w
  let m := (q.b-q.a).toNat
  let n := (q.d-q.c).toNat
  let x := (q.b+q.d-q.f).toNat
  have l : (m:Int)=q.b-q.a := by unfold m;omega
  have r : (n:Int)=q.d-q.c := by unfold n;omega
  have z : (x:Int)=q.b+q.d-q.f := by unfold x;omega
  refine ⟨m,n,x,by omega,by omega,by omega,?_,?_⟩
  · have b : move q (-q.a) (-q.c)=Frame m n x := by
      simp only [move,Frame,Box.mk.injEq];omega
    rw [←b];exact c.trans (.move _ _ _)
  rw [←u,l,r,z];unfold Box.area;rw [y];grind
end Shapes10
