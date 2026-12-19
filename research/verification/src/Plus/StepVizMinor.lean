import Plus.StepVizCorners
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

def Several (m : Mark) := ∃ i j : Face,i≠j ∧ m i=true ∧ m j=true
def Proper (m : Mark) := ∃ i : Face,i≠0 ∧ m i=false
def activeAll (i : Face) := decide (i≠0)

theorem outsidePair {m : Mark} (t : Thin m) {k : Key} (u : m (edge k).i≠m (edge k).j)
    (v : Face) (i : v≠(edge k).i) (j : v≠(edge k).j) :
    m v=m (root (edge k)) := by
  have q := List.all_eq_true.mp tests k (List.mem_finRange k)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp q
  have h := runEqual (m:=m) trees[k.val]!
    (fun l r => flat t u l (List.all_eq_true.mp a l r)) [root (edge k)]
    (v:=m (root (edge k))) (by simp)
  have e := List.all_eq_true.mp b v (allFaces v)
  simp only [beq_iff_eq,Bool.or_eq_true_iff,i,j,false_or] at e
  exact h v (List.contains_iff_mem.mp e)

theorem bothColours {m : Mark} (e : m 0=false) (a : Several m) (b : Proper m)
    (d : Bool) : ∃ i j : Face,i≠j ∧ m i=d ∧ m j=d := by
  cases d
  · obtain ⟨v,w,h⟩ := b
    exact ⟨v,0,w,h,e⟩
  exact a

theorem noThin {m : Mark} (e : m 0=false) (a : Several m) (b : Proper m) : ¬Thin m := by
  intro t
  obtain ⟨x,y,ne,p,r⟩ := a
  obtain ⟨k,u⟩ := crossing e p
  obtain ⟨r,s,f,g,h⟩ := bothColours e ⟨x,y,ne,p,r⟩ b (!m (root (edge k)))
  have w (j : Face) (v : m j=(!m (root (edge k)))) : j=(edge k).i ∨ j=(edge k).j := by
    by_cases z : j=(edge k).i
    · exact .inl z
    by_cases l : j=(edge k).j
    · exact .inr l
    have := outsidePair t u j z l;grind
  have := w r g;have := w s h;grind

abbrev Support := Vert ⊕ Hor

def boundary (m : Mark) : Support → Support → Rat
  | .inl a,.inr b => mix m a b
  | .inr b,.inl a => mix m a b
  | _,_ => 0

def minor (M : Support → Support → Rat) (a b x y : Support) :=
  M a x*M b y-M a y*M b x

def det3 (M : Support → Support → Rat) (a b c x y z : Support) :=
  M a x*minor M b c y z-M a y*minor M b c x z+M a z*minor M b c x y

def Two (M : Support → Support → Rat) :=
  (∃ a b x y,minor M a b x y≠0) ∧ ∀ a b c x y z,det3 M a b c x y z=0

theorem twoThin {m : Mark} (h : Two (boundary m)) : Thin m := by
  intro a b c d
  by_cases w : mix m a b=0
  · by_cases l : mix m a d=0
    · grind
    have t := h.2 (.inl a) (.inl c) (.inr d) (.inr b) (.inr d) (.inl a)
    simp only [det3,minor,boundary] at t
    apply fieldCancel l;grind
  have t := h.2 (.inl a) (.inl c) (.inr b) (.inr b) (.inr d) (.inl a)
  simp only [det3,minor,boundary] at t
  apply fieldCancel w;grind

theorem minimalRank {m : Mark} (e : m 0=false) (a : Several m) (b : Proper m) :
    ¬Two (boundary m) := fun h => noThin e a b (twoThin h)
#print axioms minimalRank
end Frame09
