import Plus.StepSelField
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000

def Often (S : Nat → Prop) := ∀ a,∃ b,a≤b ∧ S b
variable {S T : Nat → Prop} {q : Nat}

theorem Often.keep (h : Often S) (k : ∀ n,S n → T n) : Often T := by
  intro m
  obtain ⟨b,l,w⟩ := h m
  exact ⟨b,l,k _ w⟩

theorem Often.split (h : Often S) (P : Nat → Prop) :
    Often (fun i => S i ∧ P i) ∨ Often (fun i => S i ∧ ¬P i) := by
  by_cases g : Often (fun i => S i ∧ P i)
  · exact .inl g
  obtain ⟨m,r⟩ := Classical.not_forall.mp (show ¬∀ a,∃ b,a≤b ∧ S b ∧ P b from g)
  right;intro a
  obtain ⟨b,l,k⟩ := h (a+m)
  exact ⟨b,by omega,k,fun f => r ⟨b,by omega,k,f⟩⟩

theorem pigeon (f : Nat → Int) (k : Nat) (h : Often S)
    (l : ∀ i,S i → 0≤f i ∧ f i<k) : ∃ a, Often (fun i => S i ∧ f i=a) := by
  induction k generalizing S with
  | zero => obtain ⟨i,_,v⟩ := h 0;have := l i v;omega
  | succ k ih =>
    rcases h.split (fun i => f i=k) with g|g
    · exact ⟨_,g⟩
    obtain ⟨a,b⟩ := ih g (by rintro i ⟨m,u⟩;have := l i m;omega)
    exact ⟨a,b.keep (fun _ v => ⟨v.1.1,v.2⟩)⟩

structure Four (R : Type) where
  t : R
  x : R
  y : R
  z : R

def Close (q n : Nat) (a b : Four Int) :=
  Cong q n a.t b.t ∧ Cong q n a.x b.x ∧ Cong q n a.y b.y ∧ Cong q n a.z b.z

theorem Close.combine {a b c : Four Int} {m n : Nat} (h : Close q n a b)
    (l : m≤n) (k : Close q m b c) : Close q m a c :=
  ⟨(h.1.down l).trans k.1,(h.2.1.down l).trans k.2.1,
   (h.2.2.1.down l).trans k.2.2.1,(h.2.2.2.down l).trans k.2.2.2⟩

theorem Close.rev {a b : Four Int} {n : Nat} (h : Close q n a b) : Close q n b a :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.symm⟩

theorem cylinder (q : Nat) [Place q] (n : Nat) (f : Nat → Int) (h : Often S) :
    ∃ a, Often (fun i => S i ∧ Cong q n a (f i)) := by
  obtain ⟨a,s⟩ := pigeon (fun i => f i%M q n) (M q n).toNat h (by
    intro i _;dsimp only
    have k := Z.level q n
    exact ⟨Int.emod_nonneg _ (by omega),by have := Int.emod_lt_of_pos (f i) k;omega⟩)
  exact ⟨a,s.keep (fun i v => ⟨v.1,v.2 ▸ wrap q n (f i)⟩)⟩

theorem fourCells (q : Nat) [Place q] (n : Nat) (f : Nat → Four Int) (h : Often S) :
    ∃ a, Often (fun i => S i ∧ Close q n a (f i)) := by
  obtain ⟨t,g⟩ := cylinder q n (fun i => (f i).t) h
  obtain ⟨x,l⟩ := cylinder q n (fun i => (f i).x) g
  obtain ⟨y,k⟩ := cylinder q n (fun i => (f i).y) l
  obtain ⟨z,u⟩ := cylinder q n (fun i => (f i).z) k
  exact ⟨⟨t,x,y,z⟩,u.keep (fun _ r => ⟨r.1.1.1.1,r.1.1.1.2,r.1.1.2,r.1.2,r.2⟩)⟩
end Sel05
