import Plus.NarPatch
namespace Patch15
set_option maxHeartbeats 1600000

def band (u : Box) (vertical : Bool) (n : Nat) : Box :=
  if vertical then ⟨u.x,n*u.y⟩ else ⟨n*u.x,u.y⟩

structure Move where
  rest : Box
  unit : Box
  n : Nat
  vertical : Bool

def Move.good (A : Int) (b : Box) (m : Move) : Prop :=
  0<m.n ∧ 0<m.unit.x ∧ 0<m.unit.y ∧ m.unit.area=A ∧
    Join b (band m.unit m.vertical m.n) m.rest
instance (A : Int) (b : Box) (m : Move) : Decidable (Move.good A b m) := by
  unfold Move.good;infer_instance

variable {A : Int} {b c : Box} {us : List Key} {n : Nat} {u : Box}

theorem stacked (l : 0<n) (x : 0<u.x) (y : 0<u.y) (e : u.area=A) (v : Bool) :
    Tiles A (band u v n) (List.replicate n u.key) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have a := Tiles.one x y e
    rw [List.replicate_succ]
    by_cases z : n=0
    · subst n
      have t : band u v 1=u := by cases v <;> simp [band]
      rw [t];exact a
    have r := ih (by omega)
    have d : Join (band u v (n+1)) u (band u v n) := by
      cases v <;> simp [Join,band,Int.natCast_add,Int.add_mul] <;> grind
    exact Tiles.join d a r

def units (ls : List Move) := ls.flatMap (fun m => List.replicate m.n m.unit.key)
def labels (ls : List Move) := ls.map (fun m => m.unit.key)
def check (A : Int) (c : Box) : Box → List Move → Bool
  | b,[] => decide (b=c)
  | b,m::ms => decide (m.good A b) && check A c m.rest ms

/-- A continuation builds the entire outer box with the given inner box
    intact. Each discarded band admits a recursive tiling in its own frame. -/
def Includes (A : Int) (b c : Box) (ts : List Key) :=
  ∀ us, Tiles A c us → Tiles A b (ts++us)

theorem chain {ls : List Move} (q : check A c b ls=true) : Includes A b c (units ls) := by
  induction ls generalizing b with
  | nil =>
    simp [check] at q
    subst b;intro us h;exact h
  | cons m ms ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at q
    obtain ⟨⟨l,x,y,e,g⟩,t⟩ := q
    intro us u
    have z := Tiles.join g (stacked l x y e m.vertical) (ih t us u)
    simpa only [units,List.flatMap_cons,List.append_assoc] using z

theorem simple {ls : List Move} (h : ls.all (fun m => decide (m.n=1))=true) :
    units ls=labels ls := by
  induction ls with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have v := ih h.2
    unfold units labels at *
    simp [h.1,v]

theorem represented {ls : List Move} {k : Key} (h : k∈units ls) : k∈labels ls := by
  obtain ⟨m,l,t⟩ := List.mem_flatMap.mp h
  have v := (List.mem_replicate.mp t).2
  exact List.mem_map.mpr ⟨m,l,v.symm⟩

theorem repeated {ls : List Move} (h : ls.any (fun m => decide (1<m.n))=true) :
    ¬ (units ls).Nodup := by
  obtain ⟨m,l,t⟩ := List.any_eq_true.mp h
  have a := of_decide_eq_true t
  obtain ⟨p,q,r⟩ := List.append_of_mem l
  rw [r]
  unfold units
  rw [List.flatMap_append,List.flatMap_cons]
  intro n
  have w := (List.pairwise_append.mp (List.pairwise_append.mp n).2.1).1
  have v : (List.replicate m.n m.unit.key).Nodup := w
  generalize m.n = j at a v
  cases j with
  | zero => omega
  | succ j =>
    rw [List.replicate_succ,List.nodup_cons] at v
    exact v.1 (List.mem_replicate.mpr ⟨by omega,rfl⟩)
end Patch15
