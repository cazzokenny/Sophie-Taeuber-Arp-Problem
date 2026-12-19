import Plus.WheelRim
namespace Wheel12
set_option maxHeartbeats 1300000

/-- Two signed drops represent the same unsigned drop. -/
def Same (x y : Rat) := x=y ∨ x= -y
def tag (m e : Nat) := if e<m+m then min e (m+m-1-e) else min (e-m) (5*m-2-e)
def left (m c : Nat) := if c<m then c else m+c
def right (m c : Nat) := if c<m then m+m-1-c else 5*m-2-c
def rep (m c : Nat) := if c<m then slope m c else level 1 m (c-m+1)

/-- A complete fibre description, with labels 0,...,2m-1 and edges
0,...,4m-2. Label 2m-1 occurs once, every other label twice. -/
structure Counts (m : Nat) (d : Nat → Rat) : Prop where
  labels : ∀ e, e+1<4*m → tag m e<2*m
  classes : ∀ e f, e+1<4*m → f+1<4*m → (Same (d e) (d f) ↔ tag m e=tag m f)
  fibres : ∀ c, c<2*m →
    left m c+1<4*m ∧ right m c+1<4*m ∧
    (left m c=right m c ↔ c+1=2*m) ∧
    ∀ e, e+1<4*m → (tag m e=c ↔ e=left m c ∨ e=right m c)

variable {m e c a b : Nat}

theorem labelBound (h : e+1<4*m) : tag m e<2*m := by
  unfold tag;split <;> omega

theorem labelsExact (l : c<2*m) :
    left m c+1<4*m ∧ right m c+1<4*m ∧
    (left m c=right m c ↔ c+1=2*m) ∧
    ∀ e, e+1<4*m → (tag m e=c ↔ e=left m c ∨ e=right m c) := by
  unfold left right
  split
  · refine ⟨by omega,by omega,by omega,?_⟩
    intro e h;unfold tag;split <;> omega
  · refine ⟨by omega,by omega,by omega,?_⟩
    intro e h;unfold tag;split <;> omega

theorem repPos (h : c<2*m) : 0<rep m c := by
  unfold rep;split
  · exact slopePos (by omega)
  · exact positiveLevel (by decide) (by omega)

theorem repInj (p : a<2*m) (q : b<2*m) (h : rep m a=rep m b) : a=b := by
  unfold rep at h
  split at h <;> split at h
  · exact slopeInj (by omega) (by omega) h
  · exact False.elim (slopeEven m a (h.symm ▸ oddLevel m (b-m+1)))
  · exact False.elim (slopeEven m b (h ▸ oddLevel m (a-m+1)))
  · have := levelInj (by omega) (by omega) h;omega

theorem represented (l : e+1<4*m) :
    Same (spokeDrop (m+m) (level 1 m) e) (rep m (tag m e)) := by
  unfold spokeDrop tag
  by_cases a : e<m+m
  · rw [if_pos a,if_pos a]
    by_cases b : e<m
    · rw [show min e (m+m-1-e)=e by omega,rep,if_pos b]
      right;unfold slope;grind
    · let i := m+m-1-e
      rw [show min e (m+m-1-e)=i by unfold i;omega,rep,if_pos (show i<m by unfold i;omega)]
      have p := mirrored (by decide : (0:Rat)<1) (show e+1+i=m+m by unfold i;omega)
      have q := mirrored (by decide : (0:Rat)<1) (show e+(i+1)=m+m by unfold i;omega)
      left;unfold slope;rw [p,q]
  · rw [if_neg a,if_neg a,rep,if_neg (by omega)]
    by_cases b : e-m≤5*m-2-e
    · rw [show min (e-m) (5*m-2-e)=e-m by omega,
          show e-m-m+1=e-(m+m)+1 by omega];left;rfl
    · rw [show min (e-m) (5*m-2-e)=5*m-2-e by omega]
      left;exact mirrored (by decide) (by omega)

theorem canonicalCounts (m : Nat) : Counts m (spokeDrop (m+m) (level 1 m)) := by
  refine ⟨fun _ l => labelBound l,?_,fun _ l => labelsExact l⟩
  intro i j l h
  have u := labelBound l;have v := labelBound h
  have a := represented l;have b := represented h
  have c := repPos u;have d := repPos v
  unfold Same at *
  constructor
  · intro z;apply repInj u v;grind
  · intro k;rw [k] at a;grind

theorem spokeCounts {x : Nat → Rat} (q : Cycle (m+m) 1 x) (one : x 0=1) (p : 0<m) :
    Counts m (spokeDrop (m+m) x) := by
  have h : ∀ i, i≤m+m → x i=level 1 m i := by
    intro i t;rw [q.canonical (by decide) Peel.oddOne p t,one];simp
  have k : ∀ e, e+1<4*m → spokeDrop (m+m) x e=spokeDrop (m+m) (level 1 m) e := by
    intro i l;unfold spokeDrop;split
    · rw [h (i+1) (by omega),h i (by omega)]
    · rw [h _ (by omega)]
  refine ⟨fun _ l => labelBound l,?_,fun _ l => labelsExact l⟩
  intro i j a b
  rw [k _ a,k _ b];exact (canonicalCounts m).classes i j a b

theorem rimCounts {u : Nat → Rat} (q : Rim (m+m) u) (p : 0<m) :
    Counts m (rimDrop (m+m) u) := by
  refine ⟨fun _ l => labelBound l,?_,fun _ l => labelsExact l⟩
  intro i j a b
  rw [←(canonicalCounts m).classes i j a b]
  have x := reciprocalDrops q p (e:=i) (by omega)
  have y := reciprocalDrops q p (e:=j) (by omega)
  unfold Same;grind
end Wheel12
