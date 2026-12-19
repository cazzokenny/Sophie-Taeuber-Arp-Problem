import Plus.EqualMixed
open Std Lean.Grind Mixed
namespace Drift
set_option maxHeartbeats 1200000

inductive Dir where | a | b | c | d | e | f
open Dir

def nxt : Dir → Dir | a => b | b => c | c => d | d => e | e => f | f => a
def prev : Dir → Dir | a => f | b => a | c => b | d => c | e => d | f => e
def opp (r : Dir) := nxt (nxt (nxt r))
variable {K : Type} [Field K]

def get (t : Six K) : Dir → K
  | a => t.a | b => t.b | c => t.c
  | d => t.d | e => t.e | f => t.f

def width (r : Dir) (t : Six K) := get t r + get t (opp r)
def diff (t : Six K) (N : Dir → Six K) (i j : Dir) := get (N i) j-get t j
def D (t u : Six K) := form t u - area t
def weighted (t : Six K) (g : Dir → K) :=
  dot (C t) ⟨g a,g b,g c,g d,g e,g f⟩

/-- Full common side with both outgoing rays at its corners. The final
condition matches the lengths along each outgoing ray, measured separately
on its two owners. No symmetry of the support matrix is assumed. -/
structure Junctions (t : Six K) (N : Dir → Six K) : Prop where
  common : ∀ r, get (N r) (opp r) = -get t r
  left : ∀ r, get (N r) (nxt (nxt r)) = get t (nxt r)-get t r
  right : ∀ r, get (N r) (prev (prev r)) = get t (prev r)-get t r
  meet : ∀ r, get (C (N r)) (nxt (nxt r)) = get (C (N (nxt r))) (prev r)

variable {t : Six K} {N : Dir → Six K}
theorem adjacent (h : Junctions t N) (r : Dir) :
    diff t N r (nxt r) = diff t N (nxt r) r := by
  have ha := h.common r
  have hb := h.common (nxt r)
  have hc := h.left r
  have hd := h.right (nxt r)
  have he := h.meet r
  clear h
  cases r <;> simp only [get,opp,nxt,prev,C,diff] at * <;> grind

theorem symmetric (h : Junctions t N) (r s : Dir) :
    diff t N r s = diff t N s r := by
  have h0 : s=r ∨ s=nxt r ∨ r=nxt s ∨ s=nxt (nxt r) ∨ s=prev (prev r) ∨ s=opp r := by
    cases r <;> cases s <;> simp [nxt,prev,opp]
  rcases h0 with x|x|x|x|x|x
  · rw [x]
  · rw [x];exact adjacent h r
  · rw [x];exact (adjacent h s).symm
  · subst s
    have w := h.left r
    have v := h.right (nxt (nxt r))
    clear h
    cases r <;> simp only [diff,nxt,prev] at * <;> grind
  · subst s
    have w := h.right r
    have v := h.left (prev (prev r))
    clear h
    cases r <;> simp only [diff,nxt,prev] at * <;> grind
  · subst s
    have w := h.common r
    have v := h.common (opp r)
    clear h
    cases r <;> simp only [diff,nxt,opp] at * <;> grind

theorem row (t : Six K) (N : Dir → Six K) (i : Dir) :
    D t (N i) = weighted t (diff t N i) := by
  simp only [weighted,D,form,area,diff,dot,get];grind

theorem directional (h : Junctions t N) (i : Dir) :
    D t (N i)+D t (N (opp i)) =
    weighted t (fun r => width i (N r)-width i t) := by
  have e : ∀ r, width i (N r)-width i t = diff t N i r+diff t N (opp i) r := by
    intro r;rw [symmetric h i r,symmetric h (opp i) r];unfold width diff;grind
  rw [row,row]
  simp only [weighted,dot,e];grind
#print axioms directional
end Drift
