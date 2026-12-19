import Plus.JoinUnit
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
open Cut20
namespace Join20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable {N : Nat} {top : Bool} {d : Box}


def sheet (s k t : Int) (top : Bool) (ps : List Box) :=
  (ps.filter (takePart top)).map (tileRect s k t)

def score (u v : Rat) := Rect.weight (Rect.step u) (Rect.step v)
def unit (u v : Rat) := 0≤u ∧ u<1 ∧ 0≤v ∧ v<1
instance (u v : Rat) : Decidable (unit u v) := by unfold unit;infer_instance

theorem unitBox (u v : Rat) :
    (Rect.step u 1-Rect.step u 0)*(Rect.step v 1-Rect.step v 0)=
      if unit u v then 1 else 0 := by
  unfold unit Rect.step;grind

theorem hitNorm (a : 0<s-k) (b : 0<s) (u v : Rat) :
    ((tileRect s k t q).l≤u ∧ u<(tileRect s k t q).r ∧ (tileRect s k t q).b≤v ∧ v<(tileRect s k t q).t) ↔ hits s k t q (index (s-k) u) (index s v) := by
  simp only [tileRect,hits,←and_assoc]
  have := inSpan a (left s k t q) (left s k t q+breadth q) u
  have := inSpan b (base s q) (base s q+(q.d-q.c)) v
  grind

theorem outside {u v : Rat} (w : ¬unit u v) {l : List Rect.Box} (h : Rect.valid l) :
    total l (score u v)=0 := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have a := h q List.mem_cons_self
    have b := ih (fun p m => h _ (List.mem_cons_of_mem q m))
    rw [cons,b,score,Rect.indicator u v a]
    unfold Rect.Box.ok at a;unfold unit at w;grind

variable (J : Assembly p N s k t ps)
include J

theorem sheetOK (top : Bool) : Rect.valid (sheet s k t top ps) := by
  intro r m
  obtain ⟨q,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨u,v⟩ := List.mem_filter.mp h
  exact rectOK J u (taken.mp v).1

theorem sheetEqual (top : Bool) : Rect.equal N (sheet s k t top ps) := by
  intro r m
  obtain ⟨q,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨u,v⟩ := List.mem_filter.mp h
  exact rectArea J u (taken.mp v).1

theorem cellSum {u v : Rat} (h : unit u v) (top : Bool)
    (l : List Box) (mem : ∀ q∈l,q∈ps) :
    total (sheet s k t top l) (score u v)=
      (mass (atCell s k t top (index (s-k) u) (index s v)) l : Rat) := by
  have a := (inUnit (wide J) u).mp ⟨h.1,h.2.1⟩
  have b := (inUnit J.grid.side v).mp h.2.2
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [List.forall_mem_cons] at mem
    have t1 := pull J (top:=top) mem.1 a.1 a.2 b.1 b.2
    rw [mass,Rat.intCast_add,←ih mem.2]
    by_cases i : takePart top q=true
    · have r := rectOK J mem.1 (taken.mp i).1
      have w : sheet s k t top (q::l)=tileRect s k t q::sheet s k t top l := by simp [sheet,i]
      rw [w,cons]
      congr 1
      have j := hitNorm (q:=q) (t:=t) (wide J) J.grid.side u v
      rw [score,Rect.indicator _ _ r,Box.ind]
      split <;> split <;> grind
    have w : sheet s k t top (q::l)=sheet s k t top l := by simp [sheet,i]
    rw [w,Box.ind,if_neg (by grind),Rat.intCast_zero,Rat.zero_add]

theorem sheetCovers (top : Bool) : Rect.covers (sheet s k t top ps) := by
  intro u v
  change total (sheet s k t top ps) (score u v)-
    (Rect.step u 1-Rect.step u 0)*(Rect.step v 1-Rect.step v 0)=0
  rw [unitBox]
  by_cases h : unit u v
  · have a := (inUnit (wide J) u).mp ⟨h.1,h.2.1⟩
    have b := (inUnit J.grid.side v).mp h.2.2
    rw [cellSum J h top ps (by simp),J.grid.cover,Box.ind,
      if_pos (image J top a.1 a.2 b.1 b.2).1,if_pos h];grind
  rw [outside h (sheetOK J top),if_neg h];grind
end Join20
