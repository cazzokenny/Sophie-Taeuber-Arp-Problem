import Plus.RayHalf
import Plus.RayDecide
open Poly Junction Peel Few
namespace HalfNet
open D
set_option maxHeartbeats 1900000
variable {s : Int} {m : Nat} {ps : List Box} {p q : Box} {v w : V} {d : D}

def M (s : Int) (p : Box) : Box := ⟨2*s-p.f,2*s-p.e,p.c,p.d,2*s-p.b,2*s-p.a⟩
def Mv (s : Int) (v : V) : V := ⟨2*s-v.z,v.y⟩
def Md : D → D
  | E => W | W => E | N => L | D.L => N | S => R | D.R => S

theorem actionM (s : Int) : Action (M s) := by
  have a : (M s)=(fun p => move (mirror (turn (turn (turn (turn p))))) (2*s) 0) := by
    funext p;simp only [M,move,mirror,turn,Box.mk.injEq];grind
  rw [a]
  exact act (act (act (act (act rotate rotate) rotate) rotate) reflect) (Few.shift _ _)

theorem Half.mirror (h : Half s m ps) : Half s m (ps.map (M s)) := by
  have l := moved (actionM s) h.part
  rw [show M s (U s)=U s by simp only [M,U,Box.mk.injEq];grind] at l
  exact ⟨h.pos,h.lo,h.hi,l⟩
theorem liftM (g : p∈ps.map (M s)) (e : Cong p q) : ∃ r∈ps,Cong r q := by
  obtain ⟨r,l,rfl⟩ := List.mem_map.mp g
  exact ⟨r,l,((actionM s).iso r).trans e⟩

theorem interiorM (a : interior s v) : interior s (Mv s v) := by
  simp only [interior,Mv,V.z] at *;omega
theorem stopM (s : Int) (g : stopAt v d p) : stopAt (Mv s v) (Md d) (M s p) := by
  cases d <;> simp only [stopAt,M,Mv,Md,V.z] at * <;> omega
theorem runsM (s : Int) (g : runs ps v d) : runs (ps.map (M s)) (Mv s v) (Md d) := by
  intro q h;obtain ⟨r,l,rfl⟩ := List.mem_map.mp h
  exact stopM s (g _ l)

theorem reflectL (g : crossing s ps v w L) :
    crossing s (ps.map (M s)) (Mv s v) (Mv s w) N := by
  obtain ⟨a,b,c,f,u,k⟩ := g
  simp only [fan,rev,reduceCtorEq,or_true,false_or,or_false,false_and,true_and] at f u
  refine ⟨interiorM a,interiorM b,?_,?_,?_,?_⟩
  · simp only [toward,Mv,V.z] at *;omega
  · simp [fan] <;> exact ⟨runsM s f.2,runsM s f.1⟩
  · simp [fan,rev] <;> exact ⟨runsM s u.2,runsM s u.1⟩
  intro q h;obtain ⟨r,l,rfl⟩ := List.mem_map.mp h
  rcases k r l with t|t
  · exact .inl (stopM s t)
  exact .inr (stopM s t)

theorem bar (b : Board s ps) (v0 : interior s v)
    (e : (runs ps v E ∧ runs ps v W) ∨ (runs ps v N ∧ runs ps v S) ∨
      (runs ps v L ∧ runs ps v R)) : chord s ps := by
  unfold interior V.z at v0
  rcases e with ⟨f,h⟩|⟨f,h⟩|⟨f,h⟩
  · right;left;refine ⟨v.y,by omega,by omega,?_⟩
    intro p m
    have a := f p m;have c := h p m;have t := b.ok _ m
    simp only [stopAt,V.z,Box.ok] at a c t;omega
  · left;refine ⟨v.x,by omega,by omega,?_⟩
    intro p m
    have a := f p m;have c := h p m;have t := b.ok _ m
    simp only [stopAt,V.z,Box.ok] at a c t;omega
  right;right;refine ⟨v.x+v.y,by omega,by omega,?_⟩
  intro p m
  have a := f p m;have c := h p m;have t := b.ok _ m
  simp only [stopAt,V.z,Box.ok] at a c t;omega
end HalfNet
