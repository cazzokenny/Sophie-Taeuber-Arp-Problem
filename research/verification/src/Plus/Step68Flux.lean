import Std
namespace Cut68
set_option maxHeartbeats 1000000
variable {E V : Type}

def tot (l : List E) (f : E → Rat) := (l.map f).sum

@[simp] theorem empty (f : E → Rat) : tot [] f = 0 := rfl
@[simp] theorem add (e : E) (l : List E) (f : E → Rat) :
    tot (e::l) f = f e + tot l f := by simp [tot]
theorem rewriteSum {l : List E} {f g : E → Rat} (h : ∀ e∈l, f e=g e) :
    tot l f=tot l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.forall_mem_cons] at h
    rw [add,add,h.1,ih h.2]
theorem zeroSum {l : List E} {f : E → Rat} (h : ∀ e∈l, f e=0) :
    tot l f=0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.forall_mem_cons] at h
    rw [add,h.1,ih h.2];grind
theorem diff (l : List E) (f g : E → Rat) :
    tot l (fun e => f e - g e)=tot l f - tot l g := by
  induction l with
  | nil => simp;grind
  | cons x l ih => rw [add,add,add,ih];grind
theorem scale (l : List E) (a : Rat) (f : E → Rat) :
    tot l (fun e => a*f e)=a*tot l f := by
  induction l with
  | nil => simp
  | cons x l ih => rw [add,add,ih];grind
theorem mono {l : List E} {f g : E → Rat} (h : ∀ e∈l, f e≤g e) :
    tot l f≤tot l g := by
  induction l with
  | nil => exact Rat.le_refl
  | cons x l ih =>
    rw [List.forall_mem_cons] at h
    rw [add,add];have := ih h.2;grind
theorem nonneg {l : List E} {f : E → Rat} (h : ∀ e∈l, 0≤f e) :
    0≤tot l f := by
  rw [←zeroSum (l:=l) (f:=fun _ => 0) (by intros;rfl)]
  exact mono h
theorem nonpos {l : List E} {f : E → Rat} (h : ∀ e∈l, f e≤0) :
    tot l f≤0 := by
  rw [←zeroSum (l:=l) (f:=fun _ => 0) (by intros;rfl)]
  exact mono h

-- One distinguished term is counted once. Repetitions in the list are harmless.
theorem gap {l : List E} {f g : E → Rat} {i : E} {d : Rat} (m : i∈l)
    (h : ∀ e∈l, f e≤g e) (p : f i+d≤g i) : tot l f+d≤tot l g := by
  induction l with
  | nil => simp at m
  | cons x l ih =>
    rw [List.forall_mem_cons] at h
    rw [add,add]
    rcases List.mem_cons.mp m with rfl|m
    · have := mono h.2;grind
    have := ih m h.2;grind
theorem term {l : List E} {f : E → Rat} {i : E} (m : i∈l)
    (h : ∀ e∈l, 0≤f e) : f i≤tot l f := by
  have a := gap (f:=fun _ => 0) (g:=f) (d:=f i) m h (by grind)
  rw [zeroSum (by intros;rfl)] at a;grind

theorem chooseMin {l : List E} {p : E → Prop} (v : E → Rat) (h : ∃ i∈l, p i) :
    ∃ i∈l, p i ∧ ∀ j∈l, p j → v i≤v j := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    by_cases k : ∃ j∈l, p j
    · obtain ⟨j,m,b,a⟩ := ih k
      by_cases z : p i ∧ v i≤v j
      · refine ⟨i,by simp,z.1,?_⟩
        intro u mu hu
        rcases List.mem_cons.mp mu with rfl|mu
        · exact Rat.le_refl
        exact Rat.le_trans z.2 (a u mu hu)
      refine ⟨j,List.mem_cons_of_mem i m,b,?_⟩
      intro u mu hu;rcases List.mem_cons.mp mu with rfl|mu
      · grind
      exact a u mu hu
    obtain ⟨j,m,b⟩ := h
    have ji : j=i := (List.mem_cons.mp m).resolve_right (fun m => k ⟨j,m,b⟩)
    refine ⟨j,m,b,?_⟩
    intro u mu hu
    have ui := (List.mem_cons.mp mu).resolve_right (fun m => k ⟨u,m,hu⟩)
    grind

variable [DecidableEq V] (s t : E → V) (w : E → Rat) (l : List E)
def δ (r u : V) : Rat := if u=r then 1 else 0
def flow (r : V) := tot l (fun e => w e*(δ r (s e) - δ r (t e)))
def test (f : V → Rat) := tot l (fun e => w e*(f (s e) - f (t e)))

theorem remove (f : V → Rat) (r : V) :
    test s t w l f =
    test s t w l (fun u => if u=r then 0 else f u) + f r * flow s t w l r := by
  induction l with
  | nil => simp [test,flow];grind
  | cons x l ih =>
    unfold test flow at *
    rw [add,add,add,ih]
    unfold δ;split <;> split <;> grind

theorem conserve (f : V → Rat) (b : ∀ u, f u≠0 → flow s t w l u=0) :
    test s t w l f=0 := by
  suffices q : ∀ K : List V, ∀ g : V → Rat,
      (∀ u, g u≠0 → flow s t w l u=0) →
      (∀ e∈l, ∀ u, u=s e ∨ u=t e → g u≠0 → u∈K) → test s t w l g=0 by
    apply q (l.flatMap (fun e => [s e,t e])) f b
    intro e m u h _
    exact List.mem_flatMap.mpr ⟨e,m,by simpa using h⟩
  intro K
  induction K with
  | nil =>
    intro g _ c
    apply zeroSum
    intro e m
    have a : g (s e)=0 := Classical.byContradiction fun h =>
      List.not_mem_nil (c e m _ (.inl rfl) h)
    have d : g (t e)=0 := Classical.byContradiction fun h =>
      List.not_mem_nil (c e m _ (.inr rfl) h)
    rw [a,d];grind
  | cons r K ih =>
    intro g h k
    rw [remove s t w l g r,ih]
    · by_cases p : g r=0
      · rw [p];grind
      rw [h r p];grind
    · intro u v;apply h;split at v <;> grind
    intro e m u z v
    split at v
    · contradiction
    exact (List.mem_cons.mp (k e m u z v)).resolve_left (by assumption)

theorem terminals {a b : V} (ne : a≠b)
    (h : ∀ r, r≠a → r≠b → flow s t w l r=0) (f : V → Rat) :
    test s t w l f=f a*flow s t w l a + f b*flow s t w l b := by
  rw [remove s t w l f a,remove s t w l _ b,if_neg (Ne.symm ne)]
  have z : test s t w l (fun u => if u=b then 0 else if u=a then 0 else f u)=0 := by
    apply conserve
    intro u hu;apply h <;> split at hu <;> grind
  rw [z];grind

end Cut68
