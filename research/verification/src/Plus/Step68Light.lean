import Plus.Step68Flux
namespace Band68
open Cut68
set_option maxHeartbeats 1550000
abbrev V := Rat × Rat
def pair (x y : V) := x.1*y.2+x.2*y.1
def live (v : V) := v.1≠0 ∨ v.2≠0
def orth (x y : V) := pair x y=0
def axis (l : List V) := ∀ a∈l, a.2=0
structure Direction (t : Rat) (l : List V) : Prop where
  active : ∀ a∈l, live a
  cross : l.Pairwise orth
  hor : tot l Prod.fst=t
  ver : tot l Prod.snd=0
variable {t : Rat} {v w : V} {l k : List V}

theorem symmetric (h : orth v w) : orth w v := by unfold orth pair at *;grind
theorem reorder (e : l.Perm k) (f : V → Rat) : tot l f=tot k f := by
  induction e with
  | nil => rfl
  | cons a _ h => rw [add,add,h]
  | swap => rw [add,add,add,add];grind
  | trans _ _ a b => exact a.trans b

theorem parallel (h : Direction t l) (x : v∈l) :
    (∀ y∈l.erase v, orth v y) ∧ (l.erase v).Pairwise orth ∧
    v.1+tot (l.erase v) Prod.fst=t ∧ v.2+tot (l.erase v) Prod.snd=0 := by
  have p := List.perm_cons_erase x
  obtain ⟨a,b⟩ := List.pairwise_cons.mp (p.pairwise h.cross symmetric)
  exact ⟨a,b,by rw [←add,←reorder p,h.hor],by rw [←add,←reorder p,h.ver]⟩

theorem square (h : Direction t l) (x : v∈l) : v.2=0 ∨ 2*v.1=t := by
  obtain ⟨a,_,b,c⟩ := parallel h x
  have f : ∀ s : List V, (∀ y∈s, orth v y) →
      v.1*tot s Prod.snd+v.2*tot s Prod.fst=0 := by
    intro s
    induction s with
    | nil => rw [empty,empty];grind
    | cons y s ih =>
      intro k;rw [List.forall_mem_cons] at k
      have g := ih k.2;have j := k.1
      unfold orth pair at j
      rw [add,add];grind
  have g := f _ a
  have y : v.2*(2*v.1-t)=0 := by grind
  rcases Rat.mul_eq_zero.mp y with u|u <;> grind

theorem null (h : Direction 0 l) (u : v∈l) : v.1=0 ∨ v.2=0 := by
  have := square h u;grind

theorem nullLine (h : Direction 0 l) : axis l ∨ ∀ v∈l, v.1=0 := by
  by_cases a : axis l
  · exact .inl a
  have w : ∃ v∈l, v.2≠0 := Classical.byContradiction fun n =>
    a (fun v k => Classical.byContradiction fun e => n ⟨v,k,e⟩)
  obtain ⟨v,m,g⟩ := w
  have e := (null h m).resolve_right g
  right;intro y k
  rw [(List.perm_cons_erase m).mem_iff,List.mem_cons] at k
  rcases k with rfl|j
  · exact e
  have p := (parallel h m).1 y j
  unfold orth pair at p
  rw [e,Rat.zero_mul,Rat.zero_add] at p
  exact (Rat.mul_eq_zero.mp p).resolve_left g

theorem opposite (h : Direction 1 l) (a : v∈l) (u : v.2≠0)
    (m : w∈l.erase v) : 2*w.1=1 ∧ w.2= -v.2 := by
  have x := (square h a).resolve_left u
  have y := (parallel h a).1 w m
  have f := List.mem_of_mem_erase m
  unfold orth pair at y
  rcases square h f with b|b
  · rw [b,Rat.mul_zero,Rat.zero_add] at y
    have k := (Rat.mul_eq_zero.mp y).resolve_left u;have := h.active _ f
    unfold live at this;grind
  exact ⟨b,by grind⟩

def duo (l : List V) := ∃ c : Rat, 0<c ∧ l.Perm [(1/2,c),(1/2,-c)]
theorem dichotomy (h : Direction 1 l) : axis l ∨ duo l := by
  by_cases a : axis l
  · exact .inl a
  have w : ∃ v∈l, 0<v.2 := by
    apply Classical.byContradiction;intro n
    have z : ∀ i∈l, i.2≤0 := by
      intro i m;apply Classical.byContradiction;intro r;exact n ⟨i,m,by grind⟩
    apply a;intro i m
    have j := nonpos (l:=l.erase i) (f:=Prod.snd) (by intro y k;exact z y (List.mem_of_mem_erase k))
    have k := (parallel h m).2.2.2;have := z i m;grind
  obtain ⟨v,m,g⟩ := w
  have nz : v.2≠0 := by grind
  have i := (square h m).resolve_left nz
  have j := (parallel h m).2.1
  have k := (parallel h m).2.2.2
  have p := List.perm_cons_erase m
  have z : ∀ y∈l.erase v, 2*y.1=1 ∧ y.2= -v.2 := fun _ a => opposite h m nz a
  cases e : l.erase v with
  | nil => rw [e,empty] at k;grind
  | cons y s =>
    rw [e] at j p z
    obtain ⟨b,c⟩ := z y (by simp)
    cases s with
    | nil =>
      refine .inr ⟨v.2,g,?_⟩
      rw [show ((1/2:Rat),v.2)=v by apply Prod.ext <;> simp <;> grind,
          show ((1/2:Rat),-v.2)=y by apply Prod.ext <;> simp <;> grind]
      exact p
    | cons x xs =>
      obtain ⟨r,t⟩ := z x (by simp)
      have q := (List.pairwise_cons.mp j).1 x (by simp)
      unfold orth pair at q;grind
end Band68
