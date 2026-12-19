import Plus.RailRegular
open Poly Poly.Edge Contact Fork
open Two20
namespace Rail20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z : Int} {ps : List Box} {q C D : Box}

variable (H : Setting p s k t ps C D)
include H

def corner (x z : Int) (q : Box) := q.ind (above x z)+q.ind (below (x-1) (z-1))-
  q.ind (below (x-1) z)-q.ind (above x (z-1))
def hit (x z a b : Int) : Int := if a=x ∧ b=z then 1 else 0
def stamp (x z : Int) (q : Box) :=
  hit x z q.a q.e+hit x z q.b q.f-hit x z q.a q.f-hit x z q.b q.e

omit H in
theorem contactPoint (o : corner x z q≠0) : Point q x z := by
  simp only [corner,Box.ind,Box.has,above,below,Point] at o ⊢;grind

omit H in
theorem printRect (i : q.ok) (j : still q) (x z : Int) : corner x z q=stamp x z q := by
  simp only [still,Box.ok,corner,Box.ind,Box.has,above,below,stamp,hit] at i j ⊢
  by_cases a : x=q.a <;> by_cases b : x=q.b <;> grind

omit H in
theorem noTurn (j : moves q) (h : z-x≠q.c) (l : z-x≠q.d) : corner x z q=0 := by
  rcases j with j|j <;>
    simp only [alongX,alongZ,corner,Box.ind,Box.has,above,below] at j ⊢ <;> grind

omit H in
theorem noFrame (u : 0<s) (v : ¬Reg p s (z-x)) : corner x z (hex s)=0 := by
  obtain ⟨a,b,c⟩ := regularSides p s u
  have i : z-x≠0 := by intro h;rw [h] at v;contradiction
  have j : z-x≠s := by intro h;rw [h] at v;contradiction
  have k : z-x≠ -s := by intro h;rw [h] at v;contradiction
  simp only [corner,hex,Box.ind,Box.has,above,below];grind

theorem balance (x z : Int) : agg (corner x z) ps=corner x z (hex s) := by
  have f (L : List Box) : agg (corner x z) L=mass (above x z) L+
      mass (below (x-1) (z-1)) L-mass (below (x-1) z) L-mass (above x (z-1)) L := by
    induction L with
    | nil => rfl
    | cons q L ih => simp only [agg,mass,corner] at ih ⊢;omega
  rw [f,H.g.cover,H.g.cover,H.g.cover,H.g.cover];rfl

def layer (s k t : Int) (ps : List Box) (q : Box) :=
  decide (still q ∧ rank s k t ps q.a q.e≠t)
def away (s k t : Int) (ps : List Box) := ps.filter (layer s k t ps)

omit H in
theorem other (g : EqualGrid s p ps) (e : exceptions ps=[C,D]) (m : q∈ps) (j : ¬moves q) :
    still q ∨ q=C ∨ q=D := by
  by_cases o : para q
  · exact .inl (((sortBox (g.ok _ m)).mp o).resolve_left j)
  have y : q∈exceptions ps := List.mem_filter.mpr ⟨m,by simp [o]⟩
  right;rw [e] at y;simpa using y

theorem cancellation (l : Large p) (v : ¬Reg p s (z-x)) :
    agg (stamp x z) (away s k t ps)=0 := by
  have f (q : Box) (m : q∈ps) :
      (if layer s k t ps q then stamp x z q else 0)=
        (if rank s k t ps x z=t then 0 else corner x z q) := by
    by_cases i : moves q
    · have a := endpoints H l m i
      have b : ¬still q := fun h => (separate (H.g.ok _ m)).2 h i
      have j := noTurn i (x:=x) (z:=z) (by intro e;rw [e] at v;exact v a.1)
        (by intro e;rw [e] at v;exact v a.2)
      simp [layer,b,j]
    have y : corner x z q≠0 → rank s k t ps x z=rank s k t ps q.a q.e :=
      fun h => level H m i (contactPoint h)
    rcases other H.g H.e m i with h|rfl|rfl
    · rw [←printRect (H.g.ok _ m) h];simp [layer,h];grind
    · have r := (anchors H).1;simp [layer,r];grind
    · have r := (anchors H).2;simp [layer,r];grind
  have j (L : List Box) (u : ∀ q∈L,q∈ps) :
      agg (stamp x z) (L.filter (layer s k t ps))=
      if rank s k t ps x z=t then 0 else agg (corner x z) L := by
    induction L with
    | nil => simp [agg]
    | cons q L ih =>
      rw [List.forall_mem_cons] at u
      have b := f q u.1
      rw [List.filter_cons]
      split <;> simp only [agg,ih u.2] <;> grind
  unfold away;rw [j ps (fun _ h => h),balance H,noFrame H.g.side v];simp
end Rail20
