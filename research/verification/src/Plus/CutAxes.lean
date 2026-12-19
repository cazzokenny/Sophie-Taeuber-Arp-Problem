import Plus.CutPentagon
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
namespace Cut20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}


theorem axesArea (i : Nat) (q : Box) : (axes i q).area=q.area := by
  unfold axes;split
  · rfl
  split <;> simp only [Box.area,mirror,swapZ] <;> grind

theorem axesPara (i : Nat) (q : Box) : para (axes i q) ↔ para q := by
  unfold axes;split
  · rfl
  split <;> simp only [para,X,Y,Z,mirror,swapZ] <;> omega

theorem axesDiff (i : Nat) (q : Box) :
    lengthDiff (axes i q)=lengthDiff q ∨ lengthDiff (axes i q)= -lengthDiff q := by
  unfold axes;split
  · exact .inl rfl
  split <;> simp only [lengthDiff,J,mirror,swapZ,Int.one_mul] <;> omega

theorem axesBalance (i : Nat) (s : Int) (q : Box) :
    imbalance s (axes i q)=imbalance s q := by
  unfold imbalance delta
  rcases axesDiff i q with h|h
  · rw [h]
  rw [h,Rat.intCast_neg];grind

theorem axesList (i : Nat) (ps : List Box) :
    exceptions (ps.map (axes i))=(exceptions ps).map (axes i) := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    unfold exceptions at ih ⊢
    by_cases h : para q <;> simp [axesPara,h] <;> simpa using ih

theorem axesGrid (i : Nat) (g : EqualGrid s p ps) : EqualGrid s p (ps.map (axes i)) := by
  refine ⟨g.side,by simp [g.count],?_,?_,?_⟩
  · intro q m
    obtain ⟨r,a,rfl⟩ := List.mem_map.mp m
    exact preserve i _ (g.ok _ a)
  · intro q m
    obtain ⟨r,a,rfl⟩ := List.mem_map.mp m
    rw [axesArea,g.areas _ a]
  intro t
  have mt (l : List Box) : mass t (l.map (axes i))=mass (change i t) l := by
    induction l with
    | nil => rfl
    | cons q l ih => simp only [List.map_cons,mass,transform,ih]
  have hh : axes i (hex s)=hex s := by
    unfold axes;split
    · rfl
    split <;> simp [hex,mirror,swapZ]
  rw [mt,g.cover,←transform,hh]

def orient (i : Two20.Axis) (q : Box) := axes 1 (axes (number i) q)

theorem orientGrid (i : Two20.Axis) (g : EqualGrid s p ps) (e : exceptions ps=[C,D]) :
    EqualGrid s p (ps.map (orient i)) ∧ exceptions (ps.map (orient i))=[orient i C,orient i D] := by
  rw [show ps.map (orient i)=(ps.map (axes (number i))).map (axes 1) by rw [List.map_map];rfl]
  exact ⟨axesGrid 1 (axesGrid _ g),by rw [axesList,axesList,e];rfl⟩

theorem orientSides (i : Two20.Axis) (q : Box) : Poly.sides (orient i q)=Poly.sides q := by
  rw [orient,axesSides,axesSides]

theorem orientBalance (i : Two20.Axis) (s : Int) (q : Box) :
    imbalance s (orient i q)=imbalance s q := by
  rw [orient,axesBalance,axesBalance]

theorem orientPair (i : Two20.Axis) (u : unpaired s C D i) :
    unpaired s (orient i C) (orient i D) .y := u
end Cut20
