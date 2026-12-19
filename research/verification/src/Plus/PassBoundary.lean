import Plus.PassTravel
open Poly Poly.Edge Contact Fork
open Two20
open Rail20
namespace Path20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w : Int} {ps : List Box} {q C D : Box}

variable (H : Data p s k ps C D)
include H

def high (ps : List Box) (s y : Int) := if y=s then clip (-s) s else U ps s y
def low (ps : List Box) (s y : Int) := if y= -s then clip 0 s else V ps s y

omit H in
theorem outer (h : 0<s) (l : -s≤a) (r : a≤0) :
    Tape s (clip a s) ∧ clip a s s=s ∧ ∀ i,0≤i → i<s → Slot s (clip a s) i (a+i) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · unfold clip;omega
  · intro x b c;unfold clip;omega
  · unfold clip;omega
  intro i j k;refine ⟨by omega,by omega,?_,?_⟩ <;> unfold clip <;> omega

theorem upperTape (y : Int) : Tape s (high ps s y) := by
  have := H.g.side;unfold high;split
  · exact (outer H.g.side (by omega) (by omega)).1
  exact (rows H y).1

theorem lowerTape (y : Int) : Tape s (low ps s y) := by
  have := H.g.side;unfold low;split
  · exact (outer H.g.side (by omega) (by omega)).1
  exact (rows H y).2

theorem thresholds (h : C.d≠D.c) :
    Gate s k C.a (high ps s C.d) (low ps s C.d) ∧
    Gate s k (D.b-k) (low ps s D.c) (high ps s D.c) := by
  have := bounds H;have := H.g.side
  refine ⟨⟨upperTape H _,lowerTape H _,H.cap.pos,by omega,by omega,?_⟩,
    ⟨lowerTape H _,upperTape H _,H.cap.pos,by omega,by omega,?_⟩⟩
  · intro x a _
    have y := totalShift H a C.d
    have := extremes H a
    unfold high low;grind
  intro x a _
  have y := totalShift H a D.c
  have := extremes H a
  unfold high low;grind

omit H in
theorem Slot.valid {F : Int → Int} (a : Slot s F i x) (h : Tape s F) : 0≤i ∧ i<F s := by
  obtain ⟨l,u,c,d⟩ := a;have := h.start
  have := h.slope (a:=-s) (b:=x) (by omega) l (by omega)
  have := h.slope (a:=x+1) (b:=s) (by omega) (by omega) (by omega)
  omega

theorem nearTop (l : -s<a) (d : a≤s) (b : C.d≤a) (c : D.c≤a) (h : Reg p s a) :
    high ps s a s=s ∧ ∀ i x,Slot s (high ps s a) i x →
      -s+i≤x ∧ x+a≤i ∧ Reg p s (i-x) := by
  have z := H.g.side
  have f := outer H.g.side (a:=-s) (by omega) (by omega)
  have g := (regularSides p s H.g.side).2.1
  by_cases e : a=s
  · rw [high,if_pos e]
    refine ⟨f.2.1,?_⟩
    intro i x m
    have v := m.valid f.1
    have := f.1.unique m (f.2.2 i v.1 (by omega))
    exact ⟨by omega,by omega,by rwa [show i-x=s by omega]⟩
  have k : V ps s s=clip (-s) s := by
    funext n
    by_cases w : -s≤n
    · have v := totalShift H w s;have := extremes H w;grind
    have u : (n+s).toNat=0 := by omega
    unfold V;rw [u,sum];unfold clip;omega
  have r : Clear C D a s := by intro n v u;omega
  have n := sameCount H (by omega) (show a<s by omega) (by omega) r
  rw [k,f.2.1] at n
  rw [high,if_neg e]
  refine ⟨n,?_⟩
  intro i x m
  obtain ⟨j,t,w,y,v⟩ := travel H (by omega) (by omega) (by omega) r h g m
  rw [k] at t
  have u := t.valid f.1
  have := f.1.unique t (f.2.2 i u.1 (by omega))
  exact ⟨by omega,by omega,by rw [show i-x=j-x+s by omega];exact add v g⟩

theorem nearBase (l : -s≤a) (d : a<s) (b : a≤C.d) (c : a≤D.c) (h : Reg p s a) :
    low ps s a s=s ∧ ∀ i x,Slot s (low ps s a) i x →
      x≤i ∧ i-s≤x+a ∧ Reg p s (x-i) := by
  have z := H.g.side
  have f := outer H.g.side (a:=0) (by omega) (by omega)
  have g := (regularSides p s H.g.side).2.2
  by_cases e : a= -s
  · rw [low,if_pos e]
    refine ⟨f.2.1,?_⟩
    intro i x m
    have v := m.valid f.1
    have := f.1.unique m (f.2.2 i v.1 (by omega))
    exact ⟨by omega,by omega,by rw [show x-i=0 by omega];exact (regularSides p s z).1⟩
  have k : U ps s (-s)=clip 0 s := by
    funext n
    by_cases w : -s≤n
    · have v := totalShift H w (-s);have := extremes H w;grind
    have u : (n+s).toNat=0 := by omega
    unfold U;rw [u,sum];unfold clip;omega
  have r : Clear C D (-s) a := by intro n v u;omega
  have n := sameCount H (by omega) (show -s<a by omega) (by omega) r
  rw [k,f.2.1] at n
  rw [low,if_neg e]
  refine ⟨n.symm,?_⟩
  intro i x m
  have v := m.valid (rows H _).2
  have o : Slot s (U ps s (-s)) i i := by
    rw [k];simpa using f.2.2 i v.1 (by omega)
  obtain ⟨j,t,w,y,v⟩ := travel H (by omega) (by omega) (by omega) r g h o
  have := (rows H _).2.unique m t
  exact ⟨by omega,by omega,by rwa [this]⟩
end Path20
