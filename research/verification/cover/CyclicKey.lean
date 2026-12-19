import Patterns

open Search74 Polygon72
namespace Canon92
set_option maxHeartbeats 2000000
variable {u v w : Word}

/-- The edge after the last letter returns to the first. Move the
origin anywhere along the cycle, without reversing its direction. -/
def Turn (u v : Word) := ∃a b : Word, u=a++b ∧ v=b++a

theorem Turn.refl (u : Word) : Turn u u := ⟨[],u,rfl,(List.append_nil _).symm⟩
theorem Turn.symm : Turn u v → Turn v u := by
  rintro ⟨a,b,e,f⟩
  exact ⟨b,a,f,e⟩

theorem Turn.trans (h : Turn u v) (j : Turn v w) : Turn u w := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  obtain ⟨c,d,e,rfl⟩ := j
  rcases List.append_eq_append_iff.mp e with ⟨s,rfl,rfl⟩|⟨s,rfl,rfl⟩
  · exact ⟨s,d++b,by simp,by simp⟩
  exact ⟨a++c,s,by simp,by simp⟩

theorem Turn.map (h : Turn u v) (f : Nat → Nat) : Turn (u.map f) (v.map f) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  exact ⟨_,_,List.map_append,List.map_append⟩

theorem legPair (a b c : Nat) (s t : Word) :
    legs c a (s++(b::t)) = legs b a s ++ legs c b t := by
  induction s generalizing a with
  | nil => rfl
  | cons h s ih => simp only [List.cons_append,legs,List.cons.injEq,true_and];exact ih h

theorem Turn.edgesPerm (h : Turn u v) : (edges u).Perm (edges v) := by
  obtain ⟨a,b,rfl,rfl⟩ := h
  cases a with
  | nil => simp
  | cons l a =>
    cases b with
    | nil => simp
    | cons m b =>
      simp only [List.cons_append,edges,legPair]
      exact List.perm_append_comm

theorem legsMap (f : Nat → Nat) (a b : Nat) :
    (legs a b u).map (fun e => (f e.1,f e.2)) = legs (f a) (f b) (u.map f) := by
  induction u generalizing b with
  | nil => rfl
  | cons h t ih => simp only [List.map_cons,legs,List.cons.injEq,true_and];exact ih h

theorem edgesMap (f : Nat → Nat) (u : Word) :
    (edges u).map (fun e => (f e.1,f e.2)) = edges (u.map f) := by
  cases u with
  | nil => rfl
  | cons a t => exact legsMap f a a

/-- A minimum among a nonempty collection. Retain the witnessing
object, so the numerical choice never requires an inverse search. -/
def favorite {α β : Type} [LE β] [DecidableLE β] (f : α → β) : α → List α → α
  | a,[] => a
  | a,b::t => favorite f (if f b ≤ f a then b else a) t

theorem best {α β : Type} [LE β] [DecidableLE β] [Std.IsLinearOrder β]
    (f : α → β) (a : α) (l : List α) :
    favorite f a l∈a::l ∧ ∀b∈a::l, f (favorite f a l) ≤ f b := by
  induction l generalizing a with
  | nil =>
    simp only [favorite,List.mem_singleton]
    exact ⟨trivial,by rintro _ rfl;exact Std.le_refl _⟩
  | cons b t ih =>
    rw [favorite]
    by_cases p : f b ≤ f a
    · rw [if_pos p]
      obtain ⟨x,y⟩ := ih b
      refine ⟨List.mem_cons_of_mem _ x,?_⟩
      intro z m
      rcases List.mem_cons.mp m with rfl|h
      · exact Trans.trans (y _ List.mem_cons_self) p
      exact y _ h
    rw [if_neg p]
    obtain ⟨x,y⟩ := ih a
    refine ⟨by simp only [List.mem_cons] at x ⊢;grind,?_⟩
    intro z m
    rcases List.mem_cons.mp m with rfl|m
    · exact y _ List.mem_cons_self
    rcases List.mem_cons.mp m with rfl|h
    · exact Trans.trans (y _ List.mem_cons_self) ((Std.IsLinearOrder.le_total (f a) (f z)).resolve_right p)
    exact y _ (List.mem_cons_of_mem _ h)

def alternatives (u : Word) :=
  (List.range u.length).map fun i => u.drop i ++ u.take i

theorem spinIff : v∈u::alternatives u ↔ Turn u v := by
  constructor
  · intro e
    rcases List.mem_cons.mp e with rfl|e
    · exact Turn.refl _
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    exact ⟨_,_,(List.take_append_drop i u).symm,rfl⟩
  rintro ⟨a,b,rfl,rfl⟩
  by_cases n : b=[]
  · subst b;simp
  have t := List.length_pos_iff.mpr n
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a.length,List.mem_range.mpr
    (by simp only [List.length_append];omega),by simp⟩)

def spin (u : Word) := favorite id u (alternatives u)

theorem turnSpin (u : Word) : Turn u (spin u) := spinIff.mp (best id u (alternatives u)).1

theorem least (t : Turn u v) : spin u ≤ v := (best id u (alternatives u)).2 _ (spinIff.mpr t)

theorem spinEq (t : Turn u v) : spin u=spin v :=
  List.le_antisymm (least (t.trans (turnSpin v))) (least (t.symm.trans (turnSpin u)))

#print axioms spinEq
end Canon92
