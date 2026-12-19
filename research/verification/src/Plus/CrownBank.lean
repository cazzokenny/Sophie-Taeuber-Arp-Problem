import Plus.CrownFace
open Std Lean.Grind LinearProof
namespace Perim08
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {K : Type} [Field K]
open Poly.Spectrum
variable {T U : Type}
theorem sum_append (f : T → K) (l m : List T) :
    total f (l++m)=total f l+total f m := by
  induction l <;> simp only [List.cons_append,List.nil_append,total] <;> grind

theorem sum_perm (f : T → K) {l m : List T} (h : l.Perm m) :
    total f l=total f m := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [total,total,ih]
  | swap => simp only [total];grind
  | trans _ _ i j => exact i.trans j

theorem sum_map (f : T → K) (g : U → T) (l : List U) :
    total f (l.map g)=total (fun u => f (g u)) l := by
  induction l <;> simp_all only [List.map_nil,List.map_cons,total]

theorem sum_change {f g : T → K} {l : List T} (h : ∀i∈l,f i=g i) :
    total f l=total g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    rw [total,total,h.1,ih h.2]

theorem sum_constant (l : List T) : total (fun _ => (0:K)) l=0 := by
  induction l <;> simp only [total] <;> grind

/-- One ordered bank of whole edges on a common support. The parameter
    t is a directed coordinate along the line. Empty chains are allowed. -/
inductive Bank (h : K) (t : Pt K → K) : Pt K → Pt K → List (Side K) → Prop
  | nil {p} : Bank h t p p []
  | cons {p r : Pt K} {s : Side K} {l} :
      s.h=h → s.p=p → s.len=t s.r-t p → Bank h t s.r r l →
      Bank h t p r (s::l)

theorem Bank.telescope {h : K} {t p r l} (b : Bank h t p r l) :
    total Side.weight l=h*(t r-t p) := by
  induction b with
  | nil => rw [total];grind
  | cons a _ c _ ih => rw [total,ih,Side.weight,a,c];grind

/-- Paired interior banks traverse the same run in opposite directions.
    A frame bank has endpoint displacement L. A missing direction adds
    just a zero edge. The index counts frame banks, not elementary edges. -/
inductive Sewing (L : K) : Nat → List (Side K) → Prop
  | nil : Sewing L 0 []
  | pair {h : K} {t : Pt K → K} {p r x y n z} :
      Bank h t p r x → Bank (-h) (fun w => -t w) r p y →
      Sewing L n z → Sewing L n ((x++y)++z)
  | frame {t : Pt K → K} {p r x n z} :
      Bank L t p r x → t r-t p=L → Sewing L n z → Sewing L (n+1) (x++z)
  | missing {e : Side K} {n z} : e.len=0 → Sewing L n z → Sewing L n (e::z)
  | reorder {x y n} : x.Perm y → Sewing L n x → Sewing L n y

def copies (r : K) : Nat → K
  | 0 => 0
  | n+1 => r+copies r n

theorem Sewing.cancel {L : K} {n l} (m : Sewing L n l) :
    total Side.weight l=copies (L^2) n := by
  induction m with
  | nil => rfl
  | pair a b _ ih =>
    rw [sum_append,sum_append,a.telescope,b.telescope,ih];grind
  | frame a b _ ih => rw [sum_append,a.telescope,b,ih,copies];grind
  | missing h _ ih => rw [total,Side.weight,h,ih];grind
  | reorder p _ ih => exact (sum_perm _ p).symm.trans ih

theorem Sewing.six {L : K} {l} (m : Sewing L 6 l) :
    total Side.weight l=6*L^2 := by
  rw [m.cancel];simp only [copies];grind
end Perim08
