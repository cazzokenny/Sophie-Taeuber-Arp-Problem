import Plus.Potential
namespace Contact
set_option maxHeartbeats 1200000
def total {α : Type} (xs : List α) (f : α → Rat) := (xs.map f).sum
theorem nil {α : Type} (f : α → Rat) : total [] f=0 := rfl
theorem cons {α : Type} (a : α) (xs : List α) (f : α → Rat) :
    total (a::xs) f=f a+total xs f := rfl
theorem plus {α : Type} (xs : List α) (f g : α → Rat) :
    total xs (fun x => f x+g x)=total xs f+total xs g := by
  induction xs with
  | nil => simp [nil];grind
  | cons x xs ih => simp only [cons,ih];grind

theorem perm {α : Type} {xs ys : List α} (e : xs.Perm ys) (f : α → Rat) :
    total xs f=total ys f := by
  induction e with
  | nil => rfl
  | cons a _ ih => rw [cons,cons,ih]
  | swap a b _ => simp only [cons];grind
  | trans _ _ ih jh => exact ih.trans jh
theorem exchange {α β : Type} (xs : List α) (ys : List β) (f : α → β → Rat) :
    total xs (fun a => total ys (f a))=total ys (fun b => total xs (fun a => f a b)) := by
  induction xs with
  | nil =>
    simp only [nil];induction ys with
    | nil => rfl
    | cons x xs h => rw [cons,←h];grind
  | cons x xs ih =>
    simp only [cons,ih]
    exact (plus ys (f x) (fun b => total xs (fun a => f a b))).symm

structure Seam where
  a : Point
  b : Point
  l : Nat
  r : Nat

def side (i j : Nat) (v : Rat) := if i=j then v else 0
def atTile (i : Nat) (f : Seam → Rat) (e : Seam) := side i e.l (f e)-side i e.r (f e)
def starts (i : Nat) (e : Seam) : List Point :=
  if i=e.l then [e.a] else if i=e.r then [e.b] else []
def ends (i : Nat) (e : Seam) : List Point :=
  if i=e.l then [e.b] else if i=e.r then [e.a] else []
def area (i : Nat) (es : List Seam) :=
  total es (atTile i (fun e => det e.a e.b))

theorem cancel (i : Nat) (es : List Seam) (h : ∀ e∈es,e.l≠e.r) (f : Point → Rat) :
    total es (atTile i (fun e => det e.a e.b+f e.a-f e.b))=
    area i es + total (es.flatMap (starts i)) f - total (es.flatMap (ends i)) f := by
  unfold area
  induction es with
  | nil => simp [nil];grind
  | cons e es ih =>
    simp only [List.forall_mem_cons] at h
    simp only [cons,ih h.2,List.flatMap_cons]
    by_cases l : i=e.l
    · have u : i≠e.r := by have := h.1;omega
      simp only [atTile,side,starts,ends,if_pos l,if_neg u,List.cons_append,List.nil_append,cons];grind
    by_cases r : i=e.r
    · simp only [atTile,side,starts,ends,if_neg l,if_pos r,List.cons_append,List.nil_append,cons];grind
    simp only [atTile,side,starts,ends,if_neg l,if_neg r,List.nil_append];grind

theorem single {xs : List Nat} (h : xs.Nodup) (j : Nat) (w : Rat) :
    total xs (fun i => side i j w)=if j∈xs then w else 0 := by
  induction xs with
  | nil => simp [nil]
  | cons i xs ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp h
    rw [cons,ih v]
    simp only [List.mem_cons,side];split <;> grind

theorem minus {α : Type} (xs : List α) (f g : α → Rat) :
    total xs (fun x => f x-g x)=total xs f-total xs g := by
  induction xs with
  | nil => simp [nil];grind
  | cons x xs ih => simp only [cons,ih];grind

theorem O.totalList {α : Type} {xs : List α} {f : α → Rat} {p : Nat} (h : ∀ x ∈ xs,O p (f x)) :
    O p (total xs f) := by
  induction xs with
  | nil => exact O.zero p
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at h
    exact h.1.add (ih h.2)
end Contact
