import Plus.StepVizConclusion
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

open Poly Peel Exact
namespace Marked

inductive Motion : (Box → Box) → Prop where
  | shift (x y : Int) : Motion (fun z => move z x y)
  | flip : Motion mirror
  | rot : Motion turn
  | id : Motion id
  | comp {f g : Box → Box} : Motion f → Motion g → Motion (f ∘ g)

def Embedded (q : Rat × Rat) (s : Int) (ps : List Box) :=
  ∃ x y : Int, 0<x ∧ 0<y ∧ sc s (q.1/dimD) x ∧ sc s (q.2/dimD) y ∧
    ∃ F : Box → Box,Motion F ∧ ∃ pre post : List Box,
      ps=pre++((board false).map (place x y)).map F++post

def Tagged (q : Rat × Rat) (A : Rat) (s : Int) (p : Box) (u : List Peel.Key) :=
  ∃ ps,Covers p ps ∧ (∀ a∈ps,a.ok ∧ (a.area:Rat)=2*A*(s:Rat)^2) ∧
    ps.map (key s)=u ∧ Embedded q s ps

variable {q : Rat × Rat} {s : Int} {ps : List Box}

theorem Embedded.under (h : Embedded q s ps) {F : Box → Box} (k : Motion F) :
    Embedded q s (ps.map F) := by
  obtain ⟨x,y,a,b,c,d,G,l,r,t,rfl⟩ := h
  exact ⟨x,y,a,b,c,d,F ∘ G,.comp k l,r.map F,t.map F,by simp only [List.map_append,List.map_map];rfl⟩

theorem Embedded.inside (h : Embedded q s ps) (r t : List Box) : Embedded q s (r++ps++t) := by
  obtain ⟨x,y,a,b,c,d,G,l,u,v,rfl⟩ := h
  exact ⟨x,y,a,b,c,d,G,l,r++u,v++t,by simp [List.append_assoc]⟩

variable {A : Rat} {d : Int} {p r : Box} {u v : List Peel.Key}

theorem iso (x : Tagged q A d p u) (F : Box → Box) (G : Cell → Cell) (i : Motion F)
    (cong : ∀ p, Poly.Cong p (F p))
    (ok : ∀ p, p.ok → (F p).ok) (ind : ∀ p t, (F p).ind t=p.ind (G t)) :
    Tagged q A d (F p) u := by
  obtain ⟨ps,h,b,k,w⟩ := x
  have m (t : Cell) (l : List Box) : mass t (l.map F)=mass (G t) l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons,mass,ind,ih]
  refine ⟨ps.map F,fun t => by rw [m,h,ind],?_,?_,w.under i⟩
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    exact ⟨ok j (b j hj).1,by rw [←(cong j).sameArea];exact (b j hj).2⟩
  rw [List.map_map]
  have e : key d ∘ F = key d := funext fun a => (conKey (cong a) d).symm
  rw [e,k]

theorem shift (x : Tagged q A d p u) (a b : Int) :
    Tagged q A d (move p a b) u := by
  let G := fun t : Cell => (⟨t.x-a,t.y-b,t.z-a-b,by have := t.low;omega,by have := t.high;omega⟩ : Cell)
  apply iso x (fun p => move p a b) G (.shift a b) (fun p => .move p a b)
  · intro p hp;simp only [Box.ok,move] at *;omega
  intro p t;simp only [Box.ind,Box.has,move,G];grind

theorem flip (x : Tagged q A d p u) : Tagged q A d (mirror p) u :=
  iso x mirror (Edge.change 1) .flip Cong.mirror (Edge.preserve 1) (Edge.transform 1)

theorem rot (x : Tagged q A d p u) : Tagged q A d (turn p) u := by
  let G := fun t : Cell => (⟨t.z,-t.x-1,t.y,by have := t.high;omega,by have := t.low;omega⟩ : Cell)
  apply iso x turn G .rot Cong.turn
  · intro p hp;simp only [Box.ok,turn] at *;omega
  intro p t;simp only [Box.ind,Box.has,turn,G];grind
end Marked
end Frame09
