import Plus.WeaveLine
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Weave
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}

/-- A straight interval of cuts with no branch in its open part. -/
structure Rail (s : Int) (ps : List Box) (v : V) (d : D) (w : V) : Prop where
  dir : toward v d w
  cut : ∀x,ahead v d x → toward x d w → cuts (hex s) ps x d
  quiet : ∀x,toward v d x → toward x d w → ¬Stop s ps x

def Tail (s : Int) (ps : List Box) (v : V) (d : D) (w : V) :=
  Rail s ps v d w ∧ Stop s ps w
def Span (s : Int) (ps : List Box) (v : V) (d : D) (w : V) :=
  Tail s ps v d w ∧ Stop s ps v

theorem Rail.start (h : Rail s ps v d w) : cuts (hex s) ps v d :=
  h.cut v (.inl rfl) h.dir

theorem Rail.flip (h : Rail s ps v d w) (g : Division (hex s) ps) :
    Rail s ps w (rev d) v := by
  refine ⟨backward h.dir,?_,?_⟩
  · intro y m n
    have l : ahead v d (step y (rev d)) := by
      cases y;cases v;cases d <;> simp only [toward,ahead,step,V.mk.injEq,rev,V.z] at n ⊢ <;> omega
    have r : toward (step y (rev d)) d w := by
      rcases m with rfl|m <;> cases d <;> simp [step,toward,rev,V.z] at * <;> omega
    have e := cutBack g (h.cut _ l r)
    rw [show step (step y (rev d)) d=y by cases d <;> simp [step,rev]] at e
    exact e
  intro y m n
  have a := backward n;have b := backward m
  rw [flipDir] at a b
  exact h.quiet y a b

theorem Span.flip (h : Span s ps v d w) (g : Division (hex s) ps) :
    Span s ps w (rev d) v := ⟨⟨h.1.1.flip g,h.2⟩,h.1.2⟩

theorem Rail.single (h : cuts (hex s) ps v d) : Rail s ps v d (step v d) := by
  have eq (x : V) (a : ahead v d x) (b : toward x d (step v d)) : v=x := by
    rcases a with rfl|t
    · rfl
    cases d <;> simp only [toward,step,V.z] at * <;> omega
  refine ⟨along v d,fun x a b => eq x a b ▸ h,?_⟩
  intro x a b
  exact (away a (eq x (.inr a) b)).elim

theorem Rail.join (h : Rail s ps v d w) (l : Rail s ps w d x) (m : ¬Stop s ps w) :
    Rail s ps v d x := by
  refine ⟨advance h.dir (.inr l.dir),?_,?_⟩
  · intro y a b
    rcases parts h.dir a with t|t
    · exact h.cut _ a t
    exact l.cut _ t b
  intro y a b
  rcases parts h.dir (.inr a) with t|rfl|t
  · exact h.quiet _ a t
  · exact m
  exact l.quiet _ t b

theorem Tail.suffix (h : Tail s ps v d w) (a : ahead v d x) (b : toward x d w) :
    Tail s ps x d w :=
  ⟨⟨b,fun _ i j => h.1.cut _ (transit a i) j,fun _ i j => h.1.quiet _ (reach a i) j⟩,h.2⟩

theorem Tail.unique (h : Tail s ps v d w) (l : Tail s ps v d x) : w=x := by
  rcases parts h.1.dir (.inr l.1.dir) with f|f|f
  · exact (h.1.quiet _ l.1.dir f l.2).elim
  · exact f
  exact (l.1.quiet _ h.1.dir f h.2).elim

theorem runToStop (g : Division (hex s) ps) (a : cuts (hex s) ps v d) :
    ∃w,Tail s ps v d w := by
  suffices ∀n : Nat,∀v,cuts (hex s) ps v d → s-orderAlong d v≤n → ∃w,Tail s ps v d w from
    this (s-orderAlong d v).toNat v a (by omega)
  intro n
  induction n with
  | zero => intro x k l;have := (limits k.1).2.1;omega
  | succ n ih =>
    intro x k l
    by_cases h : Stop s ps (step x d)
    · exact ⟨_,Rail.single k,h⟩
    have f := forced g h (cutBack g k)
    rw [flipDir] at f
    have := increases (along x d)
    obtain ⟨w,r,u⟩ := ih _ f (by omega)
    exact ⟨_,(Rail.single k).join r h,u⟩

theorem extendBoth (g : Division (hex s) ps) (a : cuts (hex s) ps v d) :
    ∃x y,Span s ps x d y ∧ ahead x d v ∧ toward v d y := by
  obtain ⟨y,t,u⟩ := runToStop g a
  by_cases h : Stop s ps v
  · exact ⟨_,_,⟨⟨t,u⟩,h⟩,.inl rfl,t.dir⟩
  obtain ⟨x,l,r⟩ := runToStop g (forced g h a)
  have z := l.flip g
  rw [flipDir] at z
  exact ⟨x,y,⟨⟨z.join t h,u⟩,r⟩,.inr z.dir,t.dir⟩

#print axioms extendBoth

end Weave
