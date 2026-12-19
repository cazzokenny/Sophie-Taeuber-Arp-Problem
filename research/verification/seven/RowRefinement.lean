import WordRefinement
open Sparse97 Pack104
namespace L105
set_option maxHeartbeats 2600000

theorem imageEq (d : Layout) (m : Mono) (p : Pol) :
    signed (mono d m p) = image d m p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨l,c⟩ := t
    change signed (pos c (spot d (shift m l)) (mono d m p))=_
    rw [posEq,spotEq,ih,image]

theorem mixEq (C : K) (s n w : Nat) :
    signed (line (readK C) s n w)=mix (C.map signed) s n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [lineStep,mix,readEq,ih]

theorem sumEq (C : K) (u : Slice) :
    signed (useRow (readK C) u) = sumRows (C.map signed) u := mixEq C _ _ _

theorem paintEq (d : Layout) (m : Mono) (s n w : Nat) :
    signed (line (paint d m) s n w)=image d m (terms d s n w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [lineStep,terms]
    split
    · rfl
    rw [paint,spotEq,ih,image]

theorem entryEq (d : Layout) (s : Slice) (i : Nat) :
    signed (entry d s i) = image d (decode 10 i) (expand d s) := paintEq d _ _ _ _

theorem projectionEq (d : Layout) (v s n w : Nat) :
    signed (line (slot d v) s n w)=Chain105.combine d v s n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => rw [lineStep,Chain105.combine,slotEq,ih]

theorem beginEq (d : Layout) (P : Rows) (l : List (Nat × Fan)) :
    (beginW d P l).map signed=beginRows d P l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨i,f⟩ := t
    simp [beginW,beginRows,install,ih,List.map_map,Function.comp_def,imageEq]

theorem validEq (d : Layout) (C : K) (r : Rule) : validW d C r=valid d (C.map signed) r := by
  rw [validW,valid,doneEq,posEq,entryEq,sumEq]
  rfl

theorem extendEq (d : Layout) (C : K) (r : Rule) :
    (r.shifts.map (entry d r.target) ++ C).map signed =
    install d (expand d r.target) r.shifts (C.map signed) := by
  simp [List.map_map,Function.comp_def,entryEq,install]

theorem rowsEq (d : Layout) (rs : List Rule) (C : K) :
    (buildW d rs C).map (List.map signed) = buildRows d rs (C.map signed) := by
  induction rs generalizing C with
  | nil => rfl
  | cons r rs ih =>
    rw [buildW,buildRows,validEq]
    split
    · rw [ih,extendEq]
    rfl

#print axioms rowsEq
end L105
