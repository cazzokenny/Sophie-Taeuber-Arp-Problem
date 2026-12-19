import Plus.RailGap
open Poly Poly.Edge Contact Fork
open Two20
namespace Rail20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z : Int} {ps : List Box} {q C D : Box}

variable (H : Setting p s k t ps C D)
include H

def visit (c : Cell) (q : Box) := if moves q then q.ind c else 0

omit H in
theorem pieces (L : List Box) (g : ∀ q∈L,q.ok) (x z : Int) :
    P L x z+Q L (x+1) z=agg (visit (below x z)) L ∧
    P L x (z+1)+Q L x z=agg (visit (above x z)) L := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons q L ih =>
    rw [List.forall_mem_cons] at g
    have a : horiz x z q+vert (x+1) z q=visit (below x z) q ∧
        horiz x (z+1) q+vert x z q=visit (above x z) q := by
      by_cases b : alongX q
      · have w := (separate g.1).1 b
        have e : q.ind (below x (z+1))=q.ind (above x z) := by
          simp only [alongX,Box.ind,Box.has,above,below] at b ⊢;grind
        simp [horiz,vert,visit,moves,b,w,e]
      by_cases w : alongZ q
      · have e : q.ind (above (x+1) z)=q.ind (below x z) := by
          simp only [alongZ,Box.ind,Box.has,above,below] at w ⊢;grind
        simp [horiz,vert,visit,moves,b,w,e]
      simp [horiz,vert,visit,moves,b,w]
    have := ih g.2;simp only [P,Q,agg] at this ⊢;omega

theorem activeOuter (l : Large p) {c : Cell} (m : (hex s).has c)
    (o : c.x<t-s ∨ c.z<t-s ∨ t+k≤c.x ∨ t+k≤c.z) :
    agg (visit c) ps=1 := by
  have f (L : List Box) (u : ∀ q∈L,q∈ps) : agg (visit c) L=mass c L := by
    induction L with
    | nil => rfl
    | cons q L ih =>
      rw [List.forall_mem_cons] at u
      rw [agg,mass,ih u.2,visit]
      split
      · rfl
      next i =>
        have := central H l u.1 i
        rw [show q.ind c=0 from if_neg (by unfold Box.has;omega)]
  rw [f ps (fun _ a => a),H.g.cover,Box.ind,if_pos m]

theorem rise (l : Large p) (a : -s≤x) (b : x<s) (u : -s≤z) (v : z<s)
    (i : -s≤z-x) (j : z-x≤s) :
    rank s k t ps x z≤rank s k t ps (x+1) (z+1) ∧
    (x<t-s ∨ z<t-s ∨ t+k≤x ∨ t+k≤z →
      rank s k t ps (x+1) (z+1)=rank s k t ps x z+1) := by
  have h := H.g.side
  have w := pieces ps H.g.ok x z
  by_cases m : z-x<s
  · rw [incX a,incZ H a (by omega) u v i m]
    have := (ranges H.g x (z+1)).1;have := (ranges H.g x z).2
    refine ⟨by omega,fun o => ?_⟩
    have r := activeOuter H l (c:=above x z) (by simp only [Box.has,hex,above];omega) o
    omega
  rw [incZ H (by omega) (by omega) u v (by omega) (by omega),incX a]
  have := (ranges H.g x z).1;have := (ranges H.g (x+1) z).2
  refine ⟨by omega,fun o => ?_⟩
  have r := activeOuter H l (c:=below x z) (by simp only [Box.has,hex,below];omega) o
  omega

theorem atStart (a : -s≤x) (b : x≤0) (u : -s≤z) (v : z≤0) (m : x= -s ∨ z= -s) :
    rank s k t ps x z=0 := by
  have o := H.g.side;have r := H.left;have e := H.cap.pos
  rcases m with h|h
  · rw [h,first];unfold ramp;omega
  have l := traverse H (show -s≤ -s by omega) a z
  have n := traverse H a (show x≤s by omega) z
  rw [first] at l;rw [rightEdge H u (by omega)] at n
  unfold ramp at l n;omega

theorem atEnd (a : 0≤x) (b : x≤s) (u : 0≤z) (v : z≤s) (m : x=s ∨ z=s) :
    rank s k t ps x z=s-k := by
  have o := H.g.side;have r := H.left;have e := H.cap.pos;have t0 := H.right
  have n := traverse H (show -s≤x by omega) b z
  rw [rightEdge H (by omega) v] at n
  rcases m with h|h
  · rw [h,rightEdge H (by omega) v];unfold ramp;omega
  have l := traverse H (a:=z-s) (by omega) (show z-s≤x by omega) z
  rw [outsideLeft H u v] at l
  unfold ramp at n l;omega
end Rail20
