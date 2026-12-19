import ChainColumn
open Sparse97 Pack104
namespace Chain105
set_option maxHeartbeats 2400000

abbrev State := Word × Int

def output (d : Layout) (v : Nat) (a : Move) : State :=
 (combine d v a.numerator.1 1024 a.numerator.2,a.denominator)

def transition (d : Layout) (C : Cache) (v : Nat) (c : Int) (q : State) (a : Move) :=
  a.denominator != 0 && a.factor != 0 &&
  a.factor*a.denominator == a.multiplier*q.2 &&
  exactZero d (blend (-a.factor) (output d v a).1
    (blend a.multiplier (blend (c*q.2) (unitAt d []) (raised d q.1)) (sumRows C a.sources)))

def evaluate (d : Layout) (C : Cache) (v : Nat) : List Int → List Move → Option State
 | [],[] => some (nothing,1)
 | c::cs,a::l =>
   match evaluate d C v cs l with
   | none => none
   | some q => if transition d C v c q a then some (output d v a) else none
 | _,_ => none

def Represents (d : Layout) (x : Point) (v : Nat) (q : State) (t : Rat) :=
  Dual d x v q.1 ((q.2:Rat)*t) ∧ q.2≠0

variable {d : Layout} {C : Cache} {v : Nat} {q : State} {a : Move}
variable {x : Point} {t : Rat} {c : Int}

theorem stepOk (h : Sound d x C) (u : Represents d x v q t)
    (w : transition d C v c q a=true) :
    Represents d x v (output d v a) ((c:Rat)+x v*t) := by
  simp only [transition,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at w
  obtain ⟨⟨⟨r,f⟩,p⟩,z⟩ := w
  have k := blendFits (unitFits d x []) u.1.2 (c*q.2)
  obtain ⟨y,l⟩ := combineOk d x v a.numerator.1 1024 a.numerator.2
  have j := exactValue (blendFits l.1
    (blendFits k (sumOk h a.sources) a.multiplier) (-a.factor)) z
  have g := congrArg (fun n : Int => (n:Rat)) p
  have i := nonzero f
  have b : y=(a.denominator:Rat)*((c:Rat)+x v*t) := by
    simp only [Rat.intCast_neg,Rat.intCast_mul,mon] at j g
    grind
  rw [b] at l
  exact ⟨l,r⟩

theorem evaluateOk (h : Sound d x C) {l : List Int} {moves : List Move}
    (u : evaluate d C v l moves=some q) :
    Represents d x v q (Five.val (x v) l) := by
  induction l generalizing moves q with
  | nil =>
    cases moves with
    | nil =>
      rw [evaluate] at u
      cases u
      simp [Represents,Five.val,dualZero]
    | cons => contradiction
  | cons c l ih =>
    cases moves with
    | nil => contradiction
    | cons a moves =>
      rw [evaluate] at u
      split at u
      · contradiction
      rename_i p e
      split at u
      · rename_i f
        cases u
        exact stepOk h (ih e) f
      contradiction

theorem consequence (h : Sound d x C) {l : List Int} {moves : List Move}
    (u : (evaluate d C v l moves).any (fun w => exactZero d w.1)=true) :
    Five.val (x v) l=0 := by
  cases z : evaluate d C v l moves with
  | none => rw [z] at u;contradiction
  | some q =>
    have y := evaluateOk h z
    have e := exactValue y.1.1 (by simpa [z] using u)
    have p := nonzero y.2
    grind

def check (e : Entry) (a : Plan) : Bool :=
 e.strict.isEmpty && e.factors.all (Prime98.safe e.proof.positive) &&
 match buildRows a.layout a.rules (beginRows a.layout e.P a.initial) with
 | none => false
 | some C =>
   (evaluate a.layout C e.projection (Prime98.polynomial e.factors) a.stages).any
     (fun w => exactZero a.layout w.1)

theorem excludes {e : Entry} {a : Plan} (w : check e a=true) : Excludes e := by
  intro x b g
  obtain ⟨s,h⟩ := (Bool.and_eq_true _ _).mp w
  obtain ⟨j,p⟩ := (Bool.and_eq_true _ _).mp s
  split at h
  · contradiction
  rename_i C u
  have z := buildOk (beginOk g _ _) u
  apply Prime98.noZero b p
  simpa only [Entry.proof,j,if_true,atomValue] using consequence z h

#print axioms excludes
end Chain105
