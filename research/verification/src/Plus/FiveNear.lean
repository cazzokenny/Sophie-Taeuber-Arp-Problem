import Plus.FiveBase
namespace Five
set_option maxHeartbeats 2000000

abbrev Co := List Int
def val (x : Rat) : Co → Rat
| [] => 0
| a::l => a+x*val x l
def UnitI (x : Rat) := 0≤x ∧ x≤1
def Bound (f : Rat → Rat) := ∃ M : Rat, 0<M ∧ ∀ x,UnitI x → -M≤f x ∧ f x≤M
theorem interval (c : Rat) : ∃ M : Rat, 0<M ∧ -M≤c ∧ c≤M := by
  by_cases h : 0<c
  · exact ⟨c,h,by grind⟩
  exact ⟨1-c,by grind⟩

theorem bounded (p : Co) : Bound (fun x => val x p) := by
  induction p with
  | nil => exact ⟨1,by decide,fun _ _ => by simp only [val];decide⟩
  | cons a p ih =>
    obtain ⟨M,h,q⟩ := ih
    obtain ⟨N,k,r,t⟩ := interval (a:Rat)
    refine ⟨M+N,by grind,?_⟩
    intro x u
    obtain ⟨y,z⟩ := q x u
    have := Rat.mul_le_mul_of_nonneg_left y u.1
    have := Rat.mul_le_mul_of_nonneg_left z u.1
    have := Rat.mul_le_mul_of_nonneg_right u.2 (Rat.le_of_lt h)
    simp only [val] at *;grind

theorem lipschitz (p : Co) (a : Rat) : ∃ M : Rat, 0<M ∧
    ∀ x y, UnitI x → -a≤y → y≤a → x≤y →
    -(M*(y-x))≤val y p-val x p ∧ val y p-val x p≤M*(y-x) := by
  induction p with
  | nil => exact ⟨1,by decide,fun x y _ _ _ h => by simp only [val];grind⟩
  | cons b p ih =>
    obtain ⟨M,h,f⟩ := ih
    obtain ⟨N,k,g⟩ := bounded p
    by_cases v : 0<a
    · refine ⟨a*M+N,by have := Rat.mul_pos v h;grind,?_⟩
      intro x y u r s l
      have y0 : 0≤y := by have := u.1;grind
      obtain ⟨e,t⟩ := f x y u r s l
      obtain ⟨m,n⟩ := g x u
      have z : 0≤y-x := by grind
      have := Rat.mul_le_mul_of_nonneg_left e y0
      have := Rat.mul_le_mul_of_nonneg_left t y0
      have := Rat.mul_le_mul_of_nonneg_right s (Rat.mul_nonneg (Rat.le_of_lt h) z)
      have := Rat.mul_le_mul_of_nonneg_left m z
      have := Rat.mul_le_mul_of_nonneg_left n z
      rw [val,val];grind
    exact ⟨1,by decide,fun x y u r s l => by have := u.1;grind⟩

theorem tiny {E M : Rat} (e : 0<E) (m : 0<M) : ∃ t : Rat, 0<t ∧ M*t<E := by
  refine ⟨E/(2*M),?_,?_⟩ <;>
    have h := Rat.div_mul_cancel (a:=E) (by grind : 2*M≠0)
  · apply Rat.lt_of_mul_lt_mul_right (c:=2*M) _ (by grind);grind
  · grind

/-- Approximate intermediate value on the rationals by walking a finite mesh. -/
theorem grid (p : Co) (ends : val 0 p < 0 ∧ 0<val 1 p ∨ val 1 p < 0 ∧ 0<val 0 p)
    {ε : Rat} (e : 0<ε) : ∃ x,UnitI x ∧ -ε<val x p ∧ val x p<ε := by
  obtain ⟨M,m,f⟩ := lipschitz p 1
  obtain ⟨δ,k,l⟩ := tiny e m
  have N : ∃ n : Nat, 1≤(n:Rat)*δ := by
    let b := (1/δ).floor
    have q : 1/δ<(b:Rat)+1 := by
      have := Rat.lt_floor_add_one (1/δ)
      rw [Rat.intCast_add,Rat.intCast_ofNat] at this;exact this
    have r : 1/δ≤(↑(b.natAbs+1):Rat) := by
      have t := Rat.intCast_le_intCast.mpr (show b≤(b.natAbs:Int) by omega)
      rw [Rat.intCast_natCast] at t
      rw [Rat.natCast_add,Rat.natCast_ofNat];grind
    have t := Rat.mul_le_mul_of_nonneg_right r (Rat.le_of_lt k)
    rw [Rat.div_mul_cancel (by grind)] at t;exact ⟨b.natAbs+1,t⟩
  obtain ⟨n,hn⟩ := N
  by_cases h : ∃ x,UnitI x ∧ -ε<val x p ∧ val x p<ε
  · exact h
  let z := fun i : Nat => min ((i:Rat)*δ) 1
  have inside : ∀ i,UnitI (z i) := by
    intro i
    have t := Rat.mul_nonneg (show 0≤(i:Rat) from Rat.natCast_nonneg) (Rat.le_of_lt k)
    clear f; unfold z UnitI;grind
  have t : ∀ i, (0<val (z i) p ↔ 0<val 0 p) := by
    intro i
    induction i with
    | zero => rw [show z 0=0 by unfold z;simp;grind]
    | succ i ih =>
      let x := z i
      let y := z (i+1)
      have b : x≤y ∧ y≤x+δ := by
        unfold x y z;rw [Rat.natCast_add,Rat.natCast_ofNat];grind
      have ax : val x p≤ -ε ∨ ε≤val x p := by
        have w : ¬(-ε<val x p ∧ val x p<ε) := fun u => h ⟨x,inside i,u⟩
        grind
      have yy : UnitI y := inside (i+1)
      have ay : val y p≤ -ε ∨ ε≤val y p := by
        have w : ¬(-ε<val y p ∧ val y p<ε) := fun u => h ⟨y,yy,u⟩
        grind
      have t := f x y (inside i) (by have := yy.1;grind) yy.2 b.1
      have w := Rat.mul_le_mul_of_nonneg_left (show y-x≤δ by grind) (Rat.le_of_lt m)
      change 0<val y p ↔ 0<val 0 p
      change 0<val x p ↔ 0<val 0 p at ih
      grind
  have u := t n
  rw [show z n=1 by unfold z;grind] at u
  grind
end Five
