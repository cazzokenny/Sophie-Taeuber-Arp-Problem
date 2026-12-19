import Plus.CrownBank
open Std Lean.Grind LinearProof
namespace Perim08
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {K : Type} [Field K]
open Poly.Spectrum
/-- Undirected reachability in the graph of whole sides, including
    zero-length edges. Every T is an endpoint on at least one bank. -/
inductive Path (l : List (Side K)) : Pt K → Pt K → Prop
  | refl {p} : Path l p p
  | edge {s} : s∈l → Path l s.p s.r
  | reverse {p r} : Path l p r → Path l r p
  | join {p r t} : Path l p r → Path l r t → Path l p t

theorem Path.collapse {l : List (Side K)} {p t} (m : Path l p t)
    (h : ∀s∈l,s.p=s.r) : p=t := by
  induction m with
  | refl => rfl
  | edge e => exact h _ e
  | reverse _ a => exact a.symm
  | join _ _ a b => exact a.trans b

def Anchored (g : Diagram) (q : Nat → K) (l : List (Side K)) :=
  ∀i∈g.inner, ∃ p : Pt K, Path l (q 0,0) p ∧
    (q i=p.1 ∨ q i=p.2 ∨ q i= -(p.1+p.2))

structure Atlas where
  net : Diagram
  face : Nat → Face Form

variable (a : Atlas)
def Atlas.atFace (q : Nat → K) (i : Nat) := (a.face i).read q
def Atlas.edges (q : Nat → K) := a.net.tiles.flatMap (fun i => (a.atFace q i).edges)
def Atlas.fits (K : Type) [Field K] :=
  ∀ q : Nat → K, a.net.valid q →
    Sewing (q 0) 6 (a.edges q) ∧ Anchored a.net q (a.edges q)

def Atlas.per (q : Nat → K) (i : Nat) := (a.atFace q i).per
def Atlas.dev (q : Nat → K) (i : Nat) := (a.atFace q i).dev
theorem Atlas.sumLaw (q : Nat → K) (l : List Nat) :
    6*total Side.weight (l.flatMap (fun i => (a.atFace q i).edges)) +
      total (fun i => normD (a.dev q i)) l = total (fun i => (a.per q i)^2) l := by
  induction l with
  | nil => simp only [List.flatMap_nil,total];grind
  | cons i l ih =>
    rw [List.flatMap_cons,sum_append,total,total]
    have e := (a.atFace q i).localLaw
    unfold Face.content at e
    unfold per dev at ih ⊢
    grind

theorem Atlas.energy (m : a.fits K) {q : Nat → K} (u : a.net.valid q) :
    total (fun i => normD (a.dev q i)) a.net.tiles+(6*q 0)^2 =
      total (fun i => (a.per q i)^2) a.net.tiles := by
  have e := a.sumLaw q a.net.tiles
  have z := (m q u).1.six
  unfold edges at z;rw [z] at e
  grind

theorem Atlas.anchor_zero (m : a.fits K) {q : Nat → K} (u : a.net.valid q)
    (h : q 0=0) (c : ∀s∈a.edges q,s.p=s.r) : ∀i,q i=0 := by
  intro i
  by_cases w : i∈a.net.slots
  · rcases List.mem_cons.mp w with rfl|t
    · exact h
    obtain ⟨p,b,d⟩ := (m _ u).2 _ t
    rw [← b.collapse c] at d
    simp only [h] at d;grind
  exact u.1 _ w
end Perim08
