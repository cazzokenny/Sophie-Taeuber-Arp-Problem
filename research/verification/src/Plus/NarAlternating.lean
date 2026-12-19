import Plus.NarParity
namespace Strip
open Poly Patch15 Narrow
set_option maxHeartbeats 2200000
variable {p : Nat} {A x y d : Int} {ts : List Key}

def Both (A x y : Int) (ts : List Key) :=
  Free A (.box x y) ts ∧ Free A (.box y x) ts ∧
    Tiles A ⟨x,y⟩ ts ∧ Tiles A ⟨y,x⟩ ts

theorem single (a : 0<d) (b : 0<y) (e : d*y=A) : Both A d y [.box (d+y)] := by
  have r : y*d=A := by rw [Int.mul_comm,e]
  exact ⟨.rect a b e,by rw [Int.add_comm];exact .rect b a r,
    Tiles.one (b:=⟨d,y⟩) a b e,by rw [Int.add_comm];exact Tiles.one (b:=⟨y,d⟩) b a r⟩

theorem prepend (a : 0<d) (b : 0<y) (e : d*y=A) (u : Both A y (x-d) ts) :
    Both A x y (.box (d+y)::ts) := by
  have v := single a b e
  have h : d+(x-d)=x := by omega
  have j := Free.col b v.1 u.2.1
  have g := Free.row b v.2.1 u.1
  rw [h] at j g
  exact ⟨j,g,Tiles.join (a:=⟨x,y⟩) (b:=⟨d,y⟩) (c:=⟨x-d,y⟩) (.inl ⟨h.symm,rfl,rfl⟩) v.2.2.1 u.2.2.2,
    Tiles.join (a:=⟨y,x⟩) (b:=⟨y,d⟩) (c:=⟨y,x-d⟩) (.inr ⟨h.symm,rfl,rfl⟩) v.2.2.2 u.2.2.1⟩

def Almost (p : Nat) (A x y : Int) (n : Nat) :=
  ∃ (ts : List Key) (a : Key), Both A x y (ts++[a]) ∧ ts.Nodup ∧ a∈ts ∧
    ts.length=n+1 ∧ ∀ b∈ts, Room p A x y b

theorem initial (l : 0<d) (b : 0<y) (e : d*y=A) (h : x=2*d)
    (u : (p:Int)∣d ↔ (p:Int)∣x) : Almost p A x y 0 := by
  have g := single l b e
  have q : Both A y (x-d) [.box (d+y)] := by
    rw [show x-d=d by omega];exact ⟨g.2.1,g.1,g.2.2.2,g.2.2.1⟩
  refine ⟨[.box (d+y)],_,prepend l b e q,by simp,List.mem_cons_self,rfl,?_⟩
  intro z m
  have t := List.mem_singleton.mp m
  exact ⟨d,y,l,b,by omega,by omega,e,t,u,Iff.rfl⟩

theorem longer {n : Nat} (a : 0<d) (b : 0<y) (c : d<x) (e : d*y=A)
    (r : Different p x y) (u : (p:Int)∣d ↔ (p:Int)∣x)
    (v : (p:Int)∣(x-d) ↔ (p:Int)∣x)
    (g : Almost p A y (x-d) n) : Almost p A x y (n+1) := by
  obtain ⟨ts,z,f,m,t,l,h⟩ := g
  refine ⟨.box (d+y)::ts,z,prepend a b e f,List.nodup_cons.mpr ⟨?_,m⟩,
    List.mem_cons_of_mem _ t,by simp [l],?_⟩
  · intro k
    exact unequal r v e (h _ k) rfl
  intro j y1
  rcases List.mem_cons.mp y1 with y1|y1
  · exact ⟨d,y,a,b,c,by omega,e,y1,u,Iff.rfl⟩
  exact nextRoom a v (h _ y1)
end Strip
