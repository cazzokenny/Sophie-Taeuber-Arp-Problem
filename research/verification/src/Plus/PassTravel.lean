import Plus.PassSeam
open Poly Poly.Edge Contact Fork
open Two20
open Rail20
namespace Path20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w : Int} {ps : List Box} {q C D : Box}

variable (H : Data p s k ps C D)
include H

theorem unchanged (a : ¬Reg p s y) (x : Int) :
    Q ps (x+1) (x+y)=Q ps x (x+y) := by
  have f (L : List Box) (u : ∀ q∈L,q∈ps) : Q L (x+1) (x+y)=Q L x (x+y) := by
    induction L with
    | nil => rfl
    | cons q L ih =>
      rw [List.forall_mem_cons] at u
      have b : vert (x+1) (x+y) q=vert x (x+y) q := by
        by_cases v : alongZ q
        · have r := (regular H).2.2 _ u.1 (.inr v)
          have c : y≠q.c := by intro h;rw [h] at a;exact a r.1
          have d : y≠q.d := by intro h;rw [h] at a;exact a r.2
          simp only [vert,if_pos v,Box.ind,Box.has,above];unfold alongZ at v;grind
        simp [vert,v]
      change vert (x+1) (x+y) q+Q L (x+1) (x+y)=vert x (x+y) q+Q L x (x+y)
      rw [b,ih u.2]
  exact f ps (fun _ m => m)

def mark (p : Nat) (s w x y d : Int) :=
  (d=0 → Reg p s (x-w)) ∧ (d=1 → Reg p s (x+y-w))

omit H in
theorem refresh (u : Reg p s y) (v : Reg p s (x-w)) (d : Int) : mark p s w x y d := by
  refine ⟨fun _ => v, fun _ => ?_⟩
  rw [show x+y-w=x-w+y by omega];exact add v u

omit H in
theorem readMark {d : Int} (u : Reg p s y) (v : mark p s w x y d) (b : 0≤d ∧ d≤1) :
    Reg p s (x-w) := by
  by_cases r : d=0
  · exact v.1 r
  have := diff (v.2 (by omega)) u
  rwa [show x+y-w-y=x-w by omega] at this

theorem singleStep (c : Slot s (U ps s y) i x) (e : mark p s w x y (Q ps x (x+y))) :
    ∃ j,Slot s (V ps s (y+1)) i j ∧ j≤x ∧ x≤j+1 ∧
      mark p s w j (y+1) (Q ps (j+1) (j+(y+1))) := by
  obtain ⟨a,b,u,v⟩ := c
  have d := slide H a (by omega) y
  have g := stepP H a y
  have r := (ranges H.g x (x+y)).2
  by_cases o : Q ps x (x+y)=0
  · have f := stepQ H a y
    have h := ((rows H (y+1)).2.step x a b)
    have := (ranges H.g (x+1) (x+y+1)).2
    have p : Q ps (x+1) (x+(y+1))=0 := by rw [←Int.add_assoc];omega
    refine ⟨x,⟨a,b,by omega,by omega⟩,by omega,by omega,?_⟩
    rw [p];exact ⟨fun _ => e.1 o,by omega⟩
  have n : -s<x := by
    by_cases h : x= -s
    · have := gateZero H (.inl h) (x+y);omega
    omega
  have h := ((rows H (y+1)).2.step (x-1) (by omega) (by omega))
  have f := stepQ H (x:=x-1) (by omega) y
  rw [show x-1+1=x by omega] at h f
  rw [show x-1+y+1=x+y by omega] at f
  have := (ranges H.g (x-1) (x+y)).1
  refine ⟨x-1,⟨by omega,by omega,by omega,by rw [show x-1+1=x by omega];omega⟩,
    by omega,by omega,?_⟩
  rw [show x-1+1=x by omega,show x-1+(y+1)=x+y by omega]
  unfold mark;rw [show x-1+(y+1)=x+y by omega]
  exact ⟨by omega,e.2⟩

def Clear (C D : Box) (a b : Int) :=
  ∀ j,a<j → j<b → j≠C.d ∧ j≠D.c

theorem travel (l : -s≤a) (d : a<b) (r : b≤s) (h : Clear C D a b)
    (f : Reg p s a) (g : Reg p s b) (u : Slot s (U ps s a) i x) :
    ∃ j,Slot s (V ps s b) i j ∧ j≤x ∧ x≤j+(b-a) ∧ Reg p s (j-x) := by
  have w : ∀ n : Nat,a+n+1≤b →
      ∃ j,Slot s (V ps s (a+n+1)) i j ∧ j≤x ∧ x≤j+(n+1:Int) ∧
        mark p s x j (a+n+1) (Q ps (j+1) (j+(a+n+1))) := by
    intro n t
    induction n with
    | zero =>
      simp only [Int.natCast_zero,Int.add_zero,Int.zero_add]
      have v : Reg p s (x-x) := by rw [Int.sub_self];exact (regularSides p s H.g.side).1
      exact singleStep H u (refresh f v _)
    | succ n ih =>
      rw [Int.natCast_succ,←Int.add_assoc] at t ⊢
      obtain ⟨j,k,m,v,o⟩ := ih (by omega)
      let y := a+n+1
      have e : y=a+n+1 := rfl
      have z := h y (by omega) (by omega)
      have c : Slot s (U ps s y) i j := by
        obtain ⟨c1,c2,c3,c4⟩ := k
        exact ⟨c1,c2,(middle H (by omega) (by omega) z.1 z.2 c1).trans c3,
          (middle H (by omega) (by omega) z.1 z.2 (by omega)).trans c4⟩
      have b : mark p s x j y (Q ps j (j+y)) := by
        by_cases t : Reg p s y
        · exact refresh t (readMark t o (ranges H.g _ _).2) _
        rw [←unchanged H t];exact o
      obtain ⟨i1,i2,i3,i4,i5⟩ := singleStep H c b
      exact ⟨i1,i2,by omega,by omega,i5⟩
  obtain ⟨j,a1,a2,a3,a4⟩ := w (b-a-1).toNat (by omega)
  rw [show a+((b-a-1).toNat:Int)+1=b by omega] at a1 a4
  exact ⟨j,a1,a2,by omega,readMark g a4 (ranges H.g _ _).2⟩

theorem sameCount (l : -s≤a) (d : a<b) (r : b≤s) (h : Clear C D a b) :
    U ps s a s=V ps s b s := by
  have q := H.g.side
  have j := span (f:=fun t => U ps s t s) (show a≤b-1 by omega) (by
    intro t i e;dsimp only
    have z := h (t+1) (by omega) (by omega)
    rw [middle H (by omega) (by omega) z.1 z.2 (by omega),slide H (by omega) (by omega),
      gateZero H (.inr rfl)];omega)
  dsimp only at j
  have y := slide H (x:=s) (by omega) (by omega) (b-1)
  rw [gateZero H (.inr rfl),show b-1+1=b by omega] at y;omega
end Path20
