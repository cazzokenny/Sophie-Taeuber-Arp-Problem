import Std
namespace Atoms68
open Classical
set_option maxHeartbeats 1200000
abbrev Side (T : Type) := T → Prop
abbrev Group (T : Type) := Side (Side T)
variable {T : Type}

def Sub (A B : Side T) := ∀ x, A x → B x
infix:50 " ⊑ₐ " => Sub
def meet (A B : Side T) : Side T := fun x => A x ∧ B x
def join (A B : Side T) : Side T := fun x => A x ∨ B x
def rem (A B : Side T) : Side T := fun x => A x ∧ ¬B x
def rest (A : Side T) : Side T := fun x => ¬A x
def hit (A B : Side T) := ∃ x, A x ∧ B x
def gap (A B : Side T) := ∃ x, A x ∧ ¬B x
def away (A B : Side T) := ∃ x, ¬A x ∧ ¬B x
def mixed (A B : Side T) := hit A B ∧ gap A B
def Cross (A B : Side T) := hit A B ∧ gap A B ∧ gap B A ∧ away A B
def hull (F : Group T) : Side T := fun x => ∃ A, F A ∧ A x
def atom (F : Group T) (x y : T) := ∀ A, F A → (A x ↔ A y)
def whole (F : Group T) (A : Side T) := ∀ x y, A x → atom F x y → A y
def pair (F : Group T) (x y : T) := join (atom F x) (atom F y)

-- Test connectivity by every bipartition, so there is no graph enumeration.
def Connected (R F : Group T) (S : Side T) :=
  ∀ B : Side T, whole F B → mixed S B →
    ∃ x y, S x ∧ S y ∧ B x ∧ ¬B y ∧ R (pair F x y)

structure Laws (R : Group T) : Prop where
  proper : ∀ A, R A → (∃ x, A x) ∧ (∃ x, ¬A x)
  opposed : ∀ A, R A → ¬R (rest A)
  uncross : ∀ A B, R A → R B → Cross A B →
    R (meet A B) ∧ R (rem A B) ∧ R (rem B A) ∧ R (join A B)
structure Cluster (R F : Group T) : Prop where
  members : ∀ A, F A → R A
  start : ∃ A, F A
  propagate : ∀ (P : Group T) (A : Side T), F A → P A →
    (∀ U V, F U → F V → P U → Cross U V → P V) → ∀ B, F B → P B

structure Inventory (T : Type) where
  items : List T
  full : ∀ i, i∈items

variable {A B C : Side T} {R F : Group T} {x y z : T}

theorem ext (h : A ⊑ₐ B) (g : B ⊑ₐ A) : A=B := funext fun u => propext ⟨h u,g u⟩
theorem Sub.refl (A : Side T) : A ⊑ₐ A := fun _ a => a
theorem Sub.trans (p : A ⊑ₐ B) (q : B ⊑ₐ C) : A ⊑ₐ C := fun x a => q x (p x a)
theorem orGap (A B : Side T) : A ⊑ₐ B ∨ gap A B := by
  by_cases h : gap A B
  · exact .inr h
  exact .inl fun x a => byContradiction fun b => h ⟨x,a,b⟩
theorem Cross.flip (c : Cross A B) : Cross B A := by
  obtain ⟨⟨u,h,k⟩,f,g,v,m,n⟩ := c
  exact ⟨⟨u,k,h⟩,g,f,v,n,m⟩
theorem subHull (h : F A) : A ⊑ₐ hull F := fun _ a => ⟨A,h,a⟩
theorem atom.refl (F : Group T) (x : T) : atom F x x := fun _ _ => Iff.rfl
theorem atom.symm (h : atom F x y) : atom F y x := fun A a => (h A a).symm
theorem atom.trans (p : atom F x y) (q : atom F y z) : atom F x z :=
  fun A a => (p A a).trans (q A a)
theorem atom.ne (h : ¬atom F x y) : ∃ A, F A ∧ ¬(A x ↔ A y) := by
  apply byContradiction;intro a
  exact h fun B m => byContradiction fun g => a ⟨B,m,g⟩
theorem whole.member (h : F A) : whole F A := fun _ _ g e => (e _ h).mp g
theorem whole.hull (F : Group T) : whole F (Atoms68.hull F) := by
  rintro x y ⟨A,a,t⟩ e
  exact ⟨A,a,(e A a).mp t⟩
theorem whole.meet (a : whole F A) (b : whole F B) : whole F (Atoms68.meet A B) :=
  fun x y h e => ⟨a x y h.1 e,b x y h.2 e⟩
theorem whole.rem (a : whole F A) (b : whole F B) : whole F (Atoms68.rem A B) :=
  fun x y h e => ⟨a x y h.1 e,fun g => h.2 (b y x g e.symm)⟩
theorem whole.join (a : whole F A) (b : whole F B) : whole F (Atoms68.join A B) :=
  fun x y h e => h.imp (fun g => a x y g e) (fun g => b x y g e)
theorem whole.atom (F : Group T) (x : T) : whole F (Atoms68.atom F x) :=
  fun _ _ g h => g.trans h
theorem whole.pair (F : Group T) (x y : T) : whole F (Atoms68.pair F x y) :=
  (whole.atom F x).join (whole.atom F y)

noncomputable def mass (l : List T) (A : Side T) := (l.filter (fun i => decide (A i))).length
theorem massMono (h : A ⊑ₐ B) (l : List T) : mass l A≤mass l B := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    have := h i;unfold mass at *
    rw [List.filter_cons,List.filter_cons]
    by_cases a : A i <;> by_cases b : B i <;> simp [a,b] <;> grind

theorem massLt (h : A ⊑ₐ B) (i : T) (b : B i) (a : ¬A i)
    {l : List T} (m : i∈l) : mass l A<mass l B := by
  induction l with
  | nil => simp at m
  | cons j l ih =>
    have := h j
    have k := massMono h l
    rcases List.mem_cons.mp m with e|e
    · subst j;unfold mass at *
      simp [a,b];omega
    have u := ih e;unfold mass at *
    rw [List.filter_cons,List.filter_cons]
    by_cases v : A j <;> by_cases w : B j <;> simp [v,w] <;> grind

theorem least {U : Type} (P : U → Prop) (v : U → Nat) (e : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → v x≤v y := by
  suffices f : ∀ n, ∀ x, v x=n → P x → ∃ z, P z ∧ ∀ y, P y → v z≤v y by
    obtain ⟨x,u⟩ := e;exact f (v x) x rfl u
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x h p
    by_cases q : ∃ y, P y ∧ v y<n
    · obtain ⟨y,k,a⟩ := q;exact ih (v y) a y rfl k
    refine ⟨x,p,?_⟩
    intro y a
    have u : ¬v y<n := fun t => q ⟨y,a,t⟩
    omega

theorem minimum (I : Inventory T) {P : Group T} (h : ∃ A, P A) :
    ∃ A, P A ∧ ∀ B, P B → B ⊑ₐ A → A ⊑ₐ B := by
  obtain ⟨U,p,q⟩ := least P (mass I.items) h
  refine ⟨U,p,?_⟩
  intro B b d x a
  exact byContradiction fun e => Nat.not_lt_of_ge (q B b) (massLt d x a e (I.full x))

theorem maximum (I : Inventory T) {P : Group T} (h : ∃ A, P A) :
    ∃ A, P A ∧ ∀ B, P B → A ⊑ₐ B → B ⊑ₐ A := by
  obtain ⟨U,p,q⟩ := least P (fun A => mass I.items (rest A)) h
  refine ⟨U,p,?_⟩
  intro B b d x a
  have e : rest B ⊑ₐ rest U := fun i g t => g (d i t)
  exact byContradiction fun f => Nat.not_lt_of_ge (q B b)
    (massLt e x f (fun g => g a) (I.full x))

end Atoms68
