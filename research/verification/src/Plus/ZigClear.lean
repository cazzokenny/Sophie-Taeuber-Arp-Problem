import Plus.ZigEnd
open Poly Peel
namespace Zig
set_option maxHeartbeats 1200000
def clear (x : Nat → Rat) (n s : Nat) :=
  0<s ∧ ∀ i, i≤n → ∃ a : Int, sc s (x i) a

theorem commonScale (x : Nat → Rat) (n : Nat) : ∃ s, clear x n s := by
  have f : eventually (fun d => ∀ i, i≤n → ∃ a : Int, sc d (x i) a) := by
    induction n with
    | zero => simpa using clearRat (x 0)
    | succ n ih =>
      apply (ih.both (clearRat (x (n+1)))).imp
      intro d _ e i h
      by_cases k : i=n+1
      · rw [k];exact e.2
      exact e.1 _ (by omega)
  obtain ⟨s,h,r⟩ := f.some
  exact ⟨s.toNat,by omega,by rwa [Int.toNat_of_nonneg (by omega)]⟩

theorem minimum {P : Nat → Prop} (e : ∃ i,P i) : ∃ i,P i ∧ ∀ j,j<i → ¬P j := by
  classical
  obtain ⟨i,u⟩ := e
  induction i using Nat.strongRecOn with
  | ind n ih =>
    by_cases z : ∃ j,j<n ∧ P j
    · obtain ⟨j,r,w⟩ := z
      exact ih _ r w
    exact ⟨n,u,fun j h w => z ⟨j,h,w⟩⟩

theorem primitiveScale (x : Nat → Rat) (n : Nat) :
    ∃ s : Nat, 0<s ∧ (∀ j,j<s → ¬clear x n j) ∧ clear x n s := by
  obtain ⟨s,h,k⟩ := minimum (commonScale x n)
  exact ⟨s,h.1,k,h⟩

structure Scaled (x : Nat → Rat) (n s : Nat) (A : Nat → Int) : Prop where
  pos : 0<s
  prim : primitive s A
  grid : ∀ i, sc s (x (min i n)) (A i)

variable {n p s : Nat} {x : Nat → Rat} {A : Nat → Int}
theorem scales (x : Nat → Rat) (n : Nat) : ∃ s A, Scaled x n s A := by
  obtain ⟨s,h,k,_,w⟩ := primitiveScale x n
  have e (i : Nat) := w (min i n) (by omega)
  let a (i : Nat) := Classical.choose (e i)
  have f (i : Nat) : sc s (x (min i n)) (a i) := Classical.choose_spec (e i)
  refine ⟨s,a,h,?_,f⟩
  intro q l d z
  obtain ⟨t,eq⟩ := d
  have pt : 0<t := by
    by_cases r : t=0
    · rw [r,Nat.mul_zero] at eq;omega
    omega
  have b := Nat.mul_lt_mul_of_pos_right l pt
  rw [Nat.one_mul] at b
  apply k t (by omega)
  refine ⟨pt,?_⟩
  intro i r
  have g := f i
  obtain ⟨u,t1⟩ := z i
  rw [Nat.min_eq_left r,t1] at g
  unfold sc at g
  rw [Rat.intCast_mul,eq,Int.natCast_mul,Rat.intCast_mul] at g
  exact ⟨u,canc (Rat.natCast_pos.mpr (by omega : 0<q)) (by
    simp only [Rat.intCast_natCast] at g ⊢;grind)⟩

theorem Scaled.atI (z : Scaled x n s A) {i} (l : i≤n) : sc s (x i) (A i) := by
  simpa only [Nat.min_eq_left l] using z.grid i

theorem Scaled.flat (z : Scaled x n s A) (i : Nat) : A (min i n)=A i := by
  apply Rat.intCast_inj.mp
  rw [z.atI (show min i n≤n by omega), z.grid i]

def flip (x : Nat → Rat) (n i : Nat) := 1-x (n-i)
theorem Scaled.flipGrid (z : Scaled x n s A) :
    Scaled (flip x n) n s (fun i => (s:Int)-A (n-i)) := by
  refine ⟨z.pos,?_,?_⟩
  · intro q l d m
    apply z.prim q l d
    intro i
    have a := m (n-i)
    dsimp only at a
    rw [show n-(n-i)=min i n by omega,z.flat] at a
    exact viaD (Int.dvd_sub (Int.ofNat_dvd.mpr d) a) (by grind)
  · intro i
    unfold flip
    rw [show n-min i n=n-i by omega]
    exact sc.sub (one s) (z.atI (by omega))
end Zig
