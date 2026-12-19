import Poly.Geometry
namespace Poly
def turns (p : Box) : Nat → Box
 | 0 => p
 | i+1 => turn (turns p i)
def oriented (p : Box) (j : Nat) : Box :=
  turns (if j < 6 then p else mirror p) (j%6)
theorem orientation (p : Box) (j : Nat) : Cong p (oriented p j) := by
  have aux (q : Box) (n : Nat) : Cong q (turns q n) := by
    induction n with
    | zero => exact .refl q
    | succ n ih => exact .trans ih (.turn _)
  unfold oriented
  split
  · exact aux _ _
  · exact .trans (.mirror _) (aux _ _)
def pairOK (p q : Box) (k : Nat) : Prop :=
  let r := oriented p k
  move r (q.a-r.a) (q.c-r.c) = q
instance (p q : Box) (k : Nat) : Decidable (pairOK p q k) := by
  unfold pairOK; dsimp; infer_instance
theorem pair_sound {p q : Box} {k : Nat} (h : pairOK p q k) : Cong p q := by
  unfold pairOK at h
  dsimp only at h
  exact .trans (orientation p k) (h ▸ Cong.move _ _ _ : Cong (oriented p k) q)

def witness (ps : List Box) (i j k : Nat) : Bool :=
  match ps[i]?,ps[j]? with
  | some p,some q => decide (i < j ∧ pairOK p q k)
  | _,_ => false
theorem witness_sound {ps : List Box} {i j k : Nat} (h : witness ps i j k = true) :
    ¬ps.Pairwise (fun p q => ¬Cong p q) := by
  intro pw
  unfold witness at h
  split at h
  · rename_i p q hp hq
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hp
    obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp hq
    have z := of_decide_eq_true h
    exact List.pairwise_iff_getElem.mp pw i j hi hj z.1 (pair_sound z.2)
  · contradiction

/-- Replace loose strip bounds by the six extremal bounds. -/
def tight (p : Box) : Box :=
  ⟨max p.a (p.e-p.d), min p.b (p.f-p.c), max p.c (p.e-p.b),
   min p.d (p.f-p.a), max p.e (p.a+p.c), min p.f (p.b+p.d)⟩
theorem tight_iff (p : Box) (t : Cell) : (tight p).has t ↔ p.has t := by
  have l := t.low
  have h := t.high
  simp only [Box.has,tight]
  omega

structure Candidate where
  side : Int
  input : List Box
  i : Nat
  j : Nat
  turn : Nat

def cl (c : Candidate) := c.input.map tight
def survivor (c : Candidate) : Bool :=
  !(witness (cl c) c.i c.j c.turn)
def screen (c : Candidate) : Bool :=
  decide (c.input.length = 9 ∧ 0 < c.side ∧ c.side ≤ 504) &&
  (cl c).all (rowOK c.side 9) && (!survivor c || c.side == 504)
theorem screen_sound {c : Candidate} (h : screen c = true)
    (hp : (cl c).Pairwise fun p q => ¬Cong p q) : c.side = 504 := by
  have hne : witness (cl c) c.i c.j c.turn ≠ true := fun he => witness_sound he hp
  simp [screen,survivor,hne] at h
  exact h.2
end Poly
