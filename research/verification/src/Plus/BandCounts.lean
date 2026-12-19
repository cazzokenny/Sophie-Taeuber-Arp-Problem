import Std
namespace Band
set_option maxHeartbeats 1500000
def Size (α : Type) (n : Nat) := ∃ xs : List α, xs.length=n ∧ ∀ i, i∈xs
theorem finite (n : Nat) : Size (Fin n) n :=
  ⟨List.finRange n,List.length_finRange,List.mem_finRange⟩
theorem Size.times {α β : Type} {m n : Nat} (f : Size α m) (g : Size β n) :
    Size (α × β) (m*n) := by
  obtain ⟨xs,rfl,x⟩ := f
  obtain ⟨ys,rfl,y⟩ := g
  refine ⟨xs.flatMap (fun i => ys.map (fun j => (i,j))),?_,?_⟩
  · clear x;induction xs with
    | nil => simp
    | cons i xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_map,ih];grind
  rintro ⟨a,b⟩
  exact List.mem_flatMap.mpr ⟨a,x _,List.mem_map.mpr ⟨b,y _,rfl⟩⟩

theorem sublistBound {α : Type} {xs ys : List α}
    (d : xs.Nodup) (k : ∀ i∈xs,i∈ys) : xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨v,w,rfl⟩ := List.append_of_mem (k x List.mem_cons_self)
    have z := List.nodup_cons.mp d
    have cut : ∀ a∈xs, a∈v++w := by
      intro a ha
      have g := k a (List.mem_cons_of_mem _ ha)
      have ne : a≠x := by intro eq;subst a;exact z.1 ha
      simpa [ne] using g
    have := ih z.2 cut
    simp only [List.length_cons,List.length_append] at *
    omega

theorem Size.pigeon {α : Type} {n : Nat} (cap : Size α n)
    {xs : List α} (d : xs.Nodup) : xs.length≤n := by
  obtain ⟨ys,rfl,m⟩ := cap
  exact sublistBound d (fun i _ => m i)

theorem volume {α : Type} {xs : List (List α)} {k : Nat}
    (h : ∀ x∈xs, k≤x.length) : k*xs.length≤xs.flatten.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    have := ih h.2
    rw [List.length_cons,List.flatten_cons,List.length_append,Nat.mul_add,Nat.mul_one];omega

/-- In a stopped path, the signed horizontal displacement is shifted by 4H.
    The entry in each long column pairs an orientation with a tile index. -/
structure B (p E F H m : Nat) where
  stops : List (Fin 12 × Fin (8*H+1) × Fin (m+1) × Fin E)
  columns : List (List (Fin 12 × Fin p))
  reversible : stops.Nodup
  disjoint : columns.flatten.Nodup
  long : ∀ x∈columns,m≤x.length
  exhaustive : F≤E+stops.length+columns.length

variable {p E F H m : Nat}
theorem B.stop (b : B p E F H m) : b.stops.length≤12*(8*H+1)*(m+1)*E := by
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact ((finite 12).times ((finite _).times ((finite _).times (finite E)))).pigeon b.reversible
theorem B.tall (b : B p E F H m) : m*b.columns.length≤12*p :=
  Nat.le_trans (volume b.long) (((finite 12).times (finite p)).pigeon b.disjoint)
#print axioms B.stop
#print axioms B.tall
end Band
