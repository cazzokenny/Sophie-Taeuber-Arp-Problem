import CachedRows
open Sparse97
namespace Pack104
set_option maxHeartbeats 2100000

structure Move where
  numerator : Slice
  denominator : Int
  multiplier : Int
  factor : Int
  sources : Slice

def output (d : Layout) (a : Move) : Frac := (expand d a.numerator,a.denominator)

def transition (d : Layout) (C : Cache) (H : Pol) (c : Int) (q : Frac) (a : Move) :=
  a.denominator != 0 && a.factor != 0 &&
  a.factor*a.denominator == a.multiplier*q.2 &&
  exactZero d (blend (-a.factor) (image d [] (output d a).1)
    (blend a.multiplier (blend (c*q.2) (unitAt d []) (byForm d q.1 H)) (sumRows C a.sources)))

def evaluate (d : Layout) (C : Cache) (H : Pol) : List Int → List Move → Option Frac
 | [],[] => some ([],1)
 | c::cs,a::l =>
   match evaluate d C H cs l with
   | none => none
   | some q => if transition d C H c q a then some (output d a) else none
 | _,_ => none

def RepresentsValue (x : Point) (q : Frac) (t : Rat) := val x q.1=(q.2:Rat)*t ∧ q.2≠0

variable {d : Layout} {C : Cache} {H : Pol} {q : Frac} {a : Move}
variable {x : Point} {t : Rat} {c : Int}

theorem transitionOk (h : Sound d x C) (u : RepresentsValue x q t)
    (w : transition d C H c q a=true) :
    RepresentsValue x (output d a) ((c:Rat)+val x H*t) := by
  simp only [transition,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at w
  obtain ⟨⟨⟨v,f⟩,p⟩,r⟩ := w
  have k := blendFits (unitFits d x []) (formFits d x q.1 H) (c*q.2)
  have z := exactValue (blendFits (rowFits d x (output d a).1)
    (blendFits k (sumOk h a.sources) a.multiplier) (-a.factor)) r
  have g := congrArg (fun n : Int => (n:Rat)) p
  have i := nonzero f
  have l := u.1
  refine ⟨?_,v⟩
  simp only [Rat.intCast_neg,Rat.intCast_mul,mon,output] at z g ⊢
  grind

theorem evaluateOk (h : Sound d x C) {l : List Int} {moves : List Move}
    (u : evaluate d C H l moves=some q) :
    RepresentsValue x q (Five.val (val x H) l) := by
  induction l generalizing moves q with
  | nil =>
    cases moves with
    | nil => rw [evaluate] at u;cases u;simp [RepresentsValue,val,Five.val]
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
        exact transitionOk h (ih e) f
      contradiction

theorem consequence (h : Sound d x C) {l : List Int} {moves : List Move}
    (u : (evaluate d C H l moves).any (fun w => w.1.isEmpty)=true) :
    Five.val (val x H) l=0 := by
  cases z : evaluate d C H l moves with
  | none => rw [z] at u;contradiction
  | some q =>
    have y := evaluateOk h z
    have e : q.1=[] := by simpa [z] using u
    exact representsZero (a:=q) (x:=x) ⟨y.1,fun v => (y.2 v).elim⟩ e

structure Plan where
  layout : Layout
  initial : List (Nat × Fan)
  rules : List Rule
  stages : List Move

def check (e : Entry) (a : Plan) : Bool :=
 e.factors.all (Prime98.safe e.proof.positive) &&
 match buildRows a.layout a.rules (beginRows a.layout e.P a.initial) with
 | none => false
 | some C =>
   (evaluate a.layout C e.proof.H (Prime98.polynomial e.factors) a.stages).any (fun w => w.1.isEmpty)

def Excludes (e : Entry) :=
  ∀x : Point,(e.proof.positive=true → 0<val x e.proof.H) → ¬zeroAt x e.P

theorem excludes {e : Entry} {u : Plan} (w : check e u=true) : Excludes e := by
  intro x a g
  obtain ⟨s,h⟩ := (Bool.and_eq_true _ _).mp w
  split at h
  · contradiction
  rename_i C v
  have z := buildOk (beginOk g _ _) v
  exact Prime98.noZero a s (consequence z h)

theorem legacy {e : Entry} (w : e.accept=true) : Excludes e :=
  fun _ t => Sparse97.exclude (c:=e.proof) w t

theorem impossible {e : Entry} (h : Excludes e) (x : Point) : ¬Solution e x := by
  intro g
  apply h x
  · intro r
    simp only [Entry.proof,Bool.not_eq_true',List.isEmpty_eq_false_iff] at r
    simp only [Entry.proof,if_neg (show ¬e.strict.isEmpty=true by simpa using r),affineVal]
    exact g.2 r
  intro p hp
  obtain ⟨a,u,rfl⟩ := List.mem_map.mp hp
  rw [quadVal]
  exact g.1 _ u

#print axioms excludes
#print axioms impossible
end Pack104
