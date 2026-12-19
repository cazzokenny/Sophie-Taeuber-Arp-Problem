import Plus.NarShape
import Plus.NarWitness
namespace Lattice15
open Poly Patch15
set_option maxHeartbeats 2300000
variable {A x y : Int} {ts us : List Key} {a b c : Patch15.Box}

structure Hole (A : Int) (p q : Poly.Box) (ts : List Key) (ps : List Poly.Box) : Prop where
  fill : ∀qs, Arm14.Cut q qs → Arm14.Cut p (ps++qs)
  valid : ∀v∈ps, Sound A v
  read : (ps.map label).Perm ts

def Placed (A : Int) (b c : Patch15.Box) (ts : List Key) (x y : Int) :=
  ∃ u v ps, Hole A (rect x y b.x b.y) (rect u v c.x c.y) ts ps

theorem extend {q p r t : Poly.Box} {ps : List Poly.Box}
    (g : p.ok) (e : Covers p [q,r])
    (axis : (q.b=r.a ∧ p.a<q.b ∧ q.b<p.b) ∨ (q.d=r.c ∧ p.c<q.d ∧ q.d<p.d))
    (u : Real A q ts) (v : Hole A r t us ps) :
    ∃zs, Hole A p t (ts++us) zs := by
  obtain ⟨l,s,y,w⟩ := u
  refine ⟨l++ps,⟨?_,fun a m => (List.mem_append.mp m).elim (y a) (v.valid a),?_⟩⟩
  · intro qs h
    rw [List.append_assoc]
    exact .side g e axis s (v.fill _ h)
  · rw [List.map_append];exact w.append v.read

theorem joinPlaced {d : Patch15.Box} (j : Join a b c) (f : Tiles A b ts)
    (p : 0<c.x) (q : 0<c.y) (i : ∀x y, Placed A c d us x y) :
    Placed A a d (ts++us) x y := by
  obtain ⟨l,m,_⟩ := f.size
  rcases j with ⟨E,B,C⟩|⟨E,B,C⟩
  · have e := splitX (h:=a.y) x y l (show b.x<a.x by omega)
    rw [show a.x-b.x=c.x by omega] at e
    obtain ⟨r,t,ps,z⟩ := i (x+b.x) y
    have v := realBox f x y
    rw [←B] at v;rw [←C] at z
    exact ⟨r,t,extend (rectangle x y (by omega) (by omega)).1 e
      (.inl (by simp only [rect];grind)) v z⟩
  have e := splitY x y m (show b.y<a.y by omega) (show 0<a.x by omega)
  rw [show a.y-b.y=c.y by omega] at e
  obtain ⟨r,t,ps,z⟩ := i x (y+b.y)
  have v := realBox f x y
  rw [←B] at v;rw [←C] at z
  exact ⟨r,t,extend (rectangle x y (by omega) (by omega)).1 e
    (.inr (by simp only [rect];grind)) v z⟩

theorem place {ls : List Move} (g : check A c b ls=true) (k : Tiles A c ts) (x y : Int) :
    Placed A b c (units ls) x y := by
  induction ls generalizing x y b with
  | nil =>
    simp [check] at g
    subst b
    exact ⟨x,y,[],⟨fun _ f => f,by simp,.refl _⟩⟩
  | cons m ms ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨⟨l,u,v,e,h⟩,t⟩ := g
    have r := (chain t _ k).size
    exact joinPlaced h (stacked l u v e m.vertical) r.1 r.2.1 (fun x y => ih t x y)
end Lattice15
