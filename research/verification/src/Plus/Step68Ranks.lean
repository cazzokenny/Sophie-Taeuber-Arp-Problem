import Plus.Step68Blocks
namespace Atoms68
open Classical
set_option maxHeartbeats 1200000
variable {T : Type} {h : Side T → Nat} {A B : Side T} {F : Group T} {M : Forms T}

structure Ranks (h : Side T → Nat) : Prop where
  transfer : ∀ A, Proper A → 1≤h A+h (rest A)
  submodular : ∀ A B, Cross A B → h (meet A B)+h (join A B)≤h A+h B

theorem Cross.other (c : Cross A B) : Cross A (rest B) := by
  obtain ⟨⟨x,a,b⟩,⟨y,f,g⟩,⟨z,t,v⟩,w,u,k⟩ := c
  exact ⟨⟨y,f,g⟩,⟨x,a,fun j => j b⟩,⟨w,k,u⟩,z,v,fun j => j t⟩

theorem Cross.both (c : Cross A B) : Cross (rest A) (rest B) := c.other.flip.other.flip
theorem Cross.properMeet (c : Cross A B) : Proper (meet A B) := by
  obtain ⟨⟨x,a,b⟩,⟨y,_,d⟩,_⟩ := c
  exact ⟨⟨x,a,b⟩,y,fun k => d k.2⟩
theorem Cross.properJoin (c : Cross A B) : Proper (join A B) := by
  obtain ⟨⟨x,a,_⟩,_,_,y,d,e⟩ := c
  exact ⟨⟨x,.inl a⟩,y,fun k => k.elim d e⟩

theorem deMorgan₁ (A B : Side T) : meet (rest A) (rest B)=rest (join A B) := by
  funext i;simp [meet,join,rest]
theorem deMorgan₂ (A B : Side T) : join (rest A) (rest B)=rest (meet A B) := by
  funext i;apply propext;unfold join rest meet;grind
theorem compDiff (A B : Side T) : join A (rest B)=rest (rem B A) := by
  funext i;apply propext;unfold join rest rem;grind

theorem tight (k : Ranks h) (c : Cross A B) (u : h A+h (rest A)=1)
    (v : h B+h (rest B)=1) :
    h (meet A B)+h (rest (meet A B))=1 ∧ h (join A B)+h (rest (join A B))=1 ∧
    h (meet A B)+h (join A B)=h A+h B := by
  have p := k.transfer _ c.properMeet
  have q := k.transfer _ c.properJoin
  have j := k.submodular _ _ c
  have w := k.submodular _ _ c.both
  rw [deMorgan₁,deMorgan₂] at w;omega

theorem cutRules (k : Ranks h) (m : Blocks h M) (a : Receiver h A) (b : Receiver h B)
    (c : Cross A B) :
    Receiver h (meet A B) ∧ Receiver h (rem A B) ∧ Receiver h (rem B A) ∧
    Receiver h (join A B) := by
  obtain ⟨_,u,v⟩ := a
  obtain ⟨_,p,q⟩ := b
  have j := tight k c (by omega) (by omega)
  have d := tight k c.other (by omega) (by rw [restRest];omega)
  rw [compDiff] at d
  change h (rem A B)+h (rest (rem A B))=1 ∧ _ at d
  have s := d.2.2
  change h (rem A B)+h (rest (rem B A))=h A+h (rest B) at s
  have t := d.2.1
  rw [restRest] at t
  have i : Receiver h (meet A B) := ⟨c.properMeet,by omega,by omega⟩
  have o : Receiver h (join A B) := ⟨c.properJoin,by omega,by omega⟩
  have l : Proper (rem A B) := c.other.properMeet
  have r : Proper (rem B A) := c.flip.other.properMeet
  by_cases e : h (rem A B)=0
  · have w : Proper (rest (join A B)) := by
      obtain ⟨⟨x,f⟩,y,g⟩ := c.properJoin
      exact ⟨⟨y,g⟩,x,fun v => v f⟩
    apply False.elim
    apply noTriple m l r w e (by omega) o.2.2 _ _ _ i
    · funext z;apply propext;unfold rest meet join rem;grind
    · exact fun x f g => f.2 g.1
    · exact fun x f g => g (.inl f.1)
    exact fun x f g => g (.inr f.1)
  exact ⟨i,⟨l,by omega,by omega⟩,⟨r,by omega,by omega⟩,o⟩

theorem rules (k : Ranks h) (m : Blocks h M) : Laws (Receiver h) := by
  refine ⟨fun _ a => a.1,?_,fun _ _ a b c => cutRules k m a b c⟩
  intro A a b
  have := a.2.2;have := b.2.1;omega

theorem minimumCuts (I : Inventory T) (k : Ranks h) (m : Blocks h M)
    (g : Component (Receiver h) F) : Decomposition (Receiver h) F :=
  decompose I (rules k m) g
end Atoms68
