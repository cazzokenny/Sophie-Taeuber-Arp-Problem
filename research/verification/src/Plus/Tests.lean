import Plus.Labels
namespace Contact
set_option maxHeartbeats 1300000
variable {α β : Type}
def stamp [DecidableEq β] (b : β) (v : β) (w : Rat) := if b=v then w else 0

theorem times (xs : List α) (f : α → Rat) (a : Rat) :
    total xs (fun x => a*f x)=a*total xs f := by
  induction xs with
  | nil => simp only [nil];grind
  | cons x xs ih => simp only [cons,ih];grind

theorem byLabels [DecidableEq β] (xs : List α) (a b : α → β) (u v : α → Rat)
    (h : ∀ l, total xs (fun e => stamp l (a e) (u e))=
              total xs (fun e => stamp l (b e) (v e))) (f : β → Rat) :
    total xs (fun e => f (a e)*u e)=total xs (fun e => f (b e)*v e) := by
  suffices z : ∀ ys : List β, ∀ g : β → Rat,
      (∀ e∈xs, (g (a e)≠0 → a e∈ys) ∧ (g (b e)≠0 → b e∈ys)) →
      total xs (fun e => g (a e)*u e)=total xs (fun e => g (b e)*v e) by
    exact z (xs.map a++xs.map b) f (by
      intro e t
      exact ⟨fun _ => List.mem_append_left _ (List.mem_map.mpr ⟨e,t,rfl⟩),
        fun _ => List.mem_append_right _ (List.mem_map.mpr ⟨e,t,rfl⟩)⟩)
  intro ys
  induction ys with
  | nil =>
    intro g m
    clear h
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.forall_mem_cons] at m
      have e : g (a x)=0 ∧ g (b x)=0 := by simpa using m.1
      rw [cons,cons,ih m.2,e.1,e.2];grind
  | cons l ys ih =>
    intro g m
    let k (j : β) := if l=j then 0 else g j
    have w (j : α → β) (p : α → Rat) :
        total xs (fun e => g (j e)*p e)=total xs (fun e => k (j e)*p e)+
          g l*total xs (fun e => stamp l (j e) (p e)) := by
      rw [←times,←plus]
      apply congrArg (total xs)
      funext x;unfold k stamp;split <;> grind
    have t := ih k (by
      intro e z
      have := m e z
      unfold k
      simp only [List.mem_cons] at *
      constructor <;> split <;> grind)
    rw [w a u,w b v,h l,t]

def B (n : Nat) (xs : List Dart) := ∀ l : Support,
  total xs (fun e => stamp l (label n e) (inc e))=0
def C (n : Nat) (xs : List Dart) := ∀ l : Corner,
  total xs (fun e => stamp l (corner n e.dir e.b) 1)=
  total xs (fun e => stamp l (corner n e.dir e.a) 1)

theorem supportZero {n : Nat} {xs : List Dart} (h : B n xs) :
    total xs (fun e => (label n e).2*inc e)=0 := by
  have r := byLabels xs (label n) (label n) inc (fun _ => 0) (by
    intro l;rw [h l]
    clear h
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [cons,←ih];unfold stamp;split <;> grind) Prod.snd
  rw [r];clear h r
  induction xs with
  | nil => rfl
  | cons e es w => rw [cons,w];grind
end Contact
