import RowRefinement
open Sparse97 Pack104
namespace L105
set_option maxHeartbeats 2600000

def translate (q : Q) : Chain105.State := (signed q.1,q.2)

theorem outputEq (d : Layout) (v : Nat) (a : Move) :
    translate (outputW d v a)=Chain105.output d v a := by
  simp [translate,outputW,useRow,projectionEq,Chain105.output]

theorem moveEq (d : Layout) (C : K) (v : Nat) (c : Int) (q : Q) (a : Move) :
    transitionW d C v c q a=Chain105.transition d (C.map signed) v c (translate q) a := by
  have u : signed (outputW d v a).1=(Chain105.output d v a).1 :=
    congrArg Prod.fst (outputEq d v a)
  rw [transitionW,Chain105.transition,doneEq,posEq,u,posEq,posEq,spotEq,upEq,sumEq]
  rfl

theorem evalEq (d : Layout) (C : K) (v : Nat) (l : List Int) (a : List Move) :
    (evaluateW d C v l a).map translate=Chain105.evaluate d (C.map signed) v l a := by
  induction l generalizing a with
  | nil => cases a <;> rfl
  | cons c l ih =>
    cases a with
    | nil => rfl
    | cons p a =>
      rw [evaluateW,Chain105.evaluate,←ih]
      cases evaluateW d C v l a with
      | none => rfl
      | some q =>
        simp only [Option.map_some,moveEq]
        split
        · exact congrArg some (outputEq d v p)
        rfl

/-- The natural-number evaluator refines the same exact integer tests
    for every input, including malformed layouts and empty fans. -/
theorem checkEq (e : Entry) (a : Plan) : check e a=Chain105.check e a := by
  rw [check,Chain105.check,←beginEq,←rowsEq]
  cases buildW a.layout a.rules (beginW a.layout e.P a.initial) with
  | none => rfl
  | some C =>
    simp only [Option.map_some,←evalEq]
    cases evaluateW a.layout C e.projection (Prime98.polynomial e.factors) a.stages with
    | none => rfl
    | some q => simp [doneEq,translate]

theorem excludes {e : Entry} {a : Plan} (h : check e a=true) : Excludes e :=
  Chain105.excludes ((checkEq e a).symm.trans h)

#print axioms checkEq
#print axioms excludes
end L105
