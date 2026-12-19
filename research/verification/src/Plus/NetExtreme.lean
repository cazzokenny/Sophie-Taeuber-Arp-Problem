import Plus.NetDegree
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

/-- A straight continuation may pass through any number of junctions. -/
inductive Full (c : Graph) (d : D) : V → Prop
  | finish {v w} : c.link v d w → w∉c.nodes → Full c d v
  | more {v w} : c.link v d w → Full c d w → Full c d v
def Chordless (c : Graph) := ∀v∈c.nodes,∀d, Full c d v → Full c (rev d) v → False
def NoY (c : Graph) := ∀v∈c.nodes,∀d, Full c d v →
    Full c (nxt (nxt d)) v → Full c (rev (nxt d)) v → False

def height : D → V → Int
  | E => fun v => v.z
  | N => fun v => v.y
  | L => fun v => -v.x
  | W => fun v => -v.z
  | S => fun v => -v.y
  | R => fun v => v.x
def orderAlong : D → V → Int
  | E => fun v => v.x
  | N => fun v => v.y
  | L => fun v => -v.x
  | W => fun v => -v.x
  | S => fun v => -v.y
  | R => fun v => v.x
def tangent (d : D) := nxt (nxt d)
theorem increases (k : toward v d w) : orderAlong d v<orderAlong d w := by
  cases d <;> simp only [orderAlong,toward] at * <;> omega
theorem rises {i : D} (u : i=d ∨ i=nxt d) (k : toward v i w) :
    height d v<height d w := by
  rcases u with u|u <;> subst i <;> cases d <;>
    simp only [toward,height,nxt,V.z] at * <;> omega
theorem level {i : D} (u : i=tangent d ∨ i=rev (tangent d)) (k : toward v i w) :
    height d v=height d w := by
  rcases u with rfl|rfl <;> cases d <;>
    simp only [toward,height,tangent,nxt,rev,V.z] at * <;> omega
theorem flat {P : D → Prop} (a : star P) (h : ¬P d) (k : ¬P (nxt d)) :
    P (tangent d) ∧ P (rev (tangent d)) := by
  unfold star at a;cases d <;> simp only [tangent,nxt,rev] at * <;> grind

theorem highest {l : List V} (P : V → Prop) (f : V → Int) (a : ∃v∈l,P v) :
    ∃v∈l,P v ∧ ∀w∈l,P w → f w≤f v := by
  induction l with
  | nil => simp at a
  | cons u l ih =>
    by_cases k : ∃v∈l,P v
    · obtain ⟨v,m,h,r⟩ := ih k
      by_cases e : P u ∧ f v≤f u
      · exact ⟨u,List.mem_cons_self,e.1,List.forall_mem_cons.mpr ⟨fun _ => Int.le_refl _,
          fun w t y => Int.le_trans (r w t y) e.2⟩⟩
      exact ⟨v,List.mem_cons_of_mem _ m,h,List.forall_mem_cons.mpr ⟨by intro a;have z : ¬f v≤f u := fun t => e ⟨a,t⟩;omega,r⟩⟩
    obtain ⟨v,m,h⟩ := a
    rcases List.mem_cons.mp m with rfl|n
    · exact ⟨v,List.mem_cons_self,h,List.forall_mem_cons.mpr
        ⟨fun _ => Int.le_refl _,fun w t y => (k ⟨w,t,y⟩).elim⟩⟩
    exact (k ⟨v,n,h⟩).elim

variable {c : Graph}
theorem continueLine (g : Placed p c) (P : V → Prop) (d : D)
    (h : ∀v∈c.nodes,P v → c.wall v d)
    (l : ∀v w,P v → toward v d w → P w)
    (m : v∈c.nodes) (u : P v) : Full c d v := by
  apply Classical.byContradiction;intro n
  obtain ⟨x,i,⟨k,t⟩,b⟩ := highest (l:=c.nodes) (fun x => P x ∧ ¬Full c d x)
    (orderAlong d) ⟨v,m,u,n⟩
  obtain ⟨y,a⟩ := g.linkAt i (h _ i k)
  by_cases j : y∈c.nodes
  · have e := g.points a
    have f := b _ j ⟨l _ _ k e,fun z => t (.more a z)⟩
    exact (Int.not_le.mpr (increases e)) f
  exact t (.finish a j)

def Escapes (c : Graph) (d : D) := ∃v∈c.nodes,∃i,(i=d ∨ i=nxt d) ∧ c.free v i
theorem escape (g : Placed p c) (a : ∀v∈c.nodes,star (c.wall v)) (b : Chordless c) (d : D) :
    Escapes c d := by
  apply Classical.byContradiction;intro f
  have t : ∃v∈c.nodes,True := by
    have z := g.nonempty;revert z;cases c.nodes <;> simp
  obtain ⟨x,m,_,e⟩ := highest (fun _ => True) (height d) t
  let P (v : V) := height d v=height d x
  have k : ∀v∈c.nodes,P v → c.wall v (tangent d) ∧ c.wall v (rev (tangent d)) := by
    intro y n u
    have q (i : D) (j : i=d ∨ i=nxt d) (l : c.wall y i) : False := by
      obtain ⟨z,h⟩ := g.linkAt n l
      by_cases o : z∈c.nodes
      · have := e z o trivial;have := rises j (g.points h);unfold P at u;omega
      exact f ⟨y,n,i,j,z,h,o⟩
    exact flat (a _ n) (q _ (.inl rfl)) (q _ (.inr rfl))
  apply b x m (tangent d)
  · exact continueLine g P _ (fun v n u => (k _ n u).1)
      (fun _ _ h l => (level (d:=d) (.inl rfl) l).symm.trans h) m rfl
  exact continueLine g P _ (fun v n u => (k _ n u).2)
      (fun _ _ h l => (level (d:=d) (.inr rfl) l).symm.trans h) m rfl

end Net45
