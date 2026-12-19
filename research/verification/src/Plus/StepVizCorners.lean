import Plus.StepVizReach
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

abbrev Mark := Face → Bool
def score (m : Mark) (i : Face) : Rat := if m i then 1 else 0
def mix (m : Mark) (a : Vert) (b : Hor) :=
  total faces (fun i => (X a i:Rat)*Y b i*score m i)

theorem missing {a : Vert} {b : Hor} (h : absent a b=true) (m : Mark) : mix m a b=0 := by
  have k := List.all_eq_true.mp (List.all_eq_true.mp blank a (Cert.vxAll a)) b (Cert.vyAll b)
  simp only [h,Bool.not_true,Bool.false_or] at k
  apply sumZero;intro i t
  have g : X a i*Y b i=0 := eq_of_beq (List.all_eq_true.mp k i t)
  rw [←Rat.intCast_mul,g];simp

theorem value (k : Key) (m : Mark) :
    mix m (edge k).a (edge k).b=score m (edge k).i-score m (edge k).j := by
  let f (v : Face) (i : Face) : Rat := if i=v then score m i else 0
  have u (v : Face) : total faces (f v)=score m v := oneSum faceOnce (allFaces v) (score m)
  calc
    _ = total faces (fun i => f (edge k).i i+(-1)*f (edge k).j i) := by
      apply sumEq;intro i _;dsimp only;rw [←Rat.intCast_mul,contactCoeffs]
      unfold label f;split <;> split <;> simp <;> grind
    _ = _ := by rw [addSum,mulSum,u,u];grind

theorem runEqual {m : Mark} {v : Bool} (L : List Key)
    (h : ∀ k∈L,m (edge k).i=m (edge k).j) (S : List Face) (g : ∀ i∈S,m i=v) :
    ∀ i∈run L S,m i=v := by
  induction L generalizing S with
  | nil => exact g
  | cons a L ih =>
    rw [run]
    apply ih (fun k t => h k (by simp [t]))
    have e := h a (by simp)
    split
    · rename_i u;have p := g _ (List.contains_iff_mem.mp u)
      exact List.forall_mem_cons.mpr ⟨e.symm.trans p,g⟩
    split
    · rename_i u;have p := g _ (List.contains_iff_mem.mp u)
      exact List.forall_mem_cons.mpr ⟨e.trans p,g⟩
    exact g

theorem crossing {m : Mark} (e : m 0=false) {i : Face} (t : m i=true) :
    ∃ k,m (edge k).i≠m (edge k).j := by
  apply Classical.byContradiction;intro h
  have p := runEqual (m:=m) trees[50]! (fun k _ =>
    Classical.byContradiction fun r => h ⟨k,r⟩) [0] (v:=false) (by simp [e])
  have r := p i (List.contains_iff_mem.mp (List.all_eq_true.mp initialReach i (allFaces i)))
  grind

def Thin (m : Mark) := ∀ a b c d,mix m a b*mix m c d=mix m a d*mix m c b

theorem flat {m : Mark} (h : Thin m) {k : Key} (e : m (edge k).i≠m (edge k).j)
    (u : Key) (w : incompatible (edge k) (edge u)=true) : m (edge u).i=m (edge u).j := by
  have r := h (edge k).a (edge k).b (edge u).a (edge u).b
  have b : mix m (edge k).a (edge k).b*mix m (edge u).a (edge u).b=0 := by
    rw [r];rcases Bool.or_eq_true_iff.mp w with a|a <;> rw [missing a] <;> grind
  rw [value,value] at b
  unfold score at b
  split at b <;> split at b <;> split at b <;> split at b <;> grind
end Frame09
