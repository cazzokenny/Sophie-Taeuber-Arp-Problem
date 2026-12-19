import Plus.Parameters
/-! The lower product margin treats all N at least 4 at once. N=2 has
three directly calculated terms in each large-clipped arm. -/
namespace Peel.Frame
set_option maxHeartbeats 1500000
variable (f : Frame)

theorem armFit (q : 4≤f.N) (i : Nat) (hi : 2*(i:Rat)+5≤2*f.r ∨ 2*(i:Rat)+3=2*f.r) :
    1 < f.A i ∧ 1 < f.B i := by
  have h := f.rad; have m := f.mul
  have t : 16 ≤ f.N^2 := by
    have := Rat.mul_le_mul_of_nonneg_left q (Rat.le_of_lt f.Npos)
    grind
  have r4 : 4<f.r := by grind
  have ca : 25*(2*f.r-1)<54*f.N^2 := by grind
  have cb : 25*(2*f.r-1)<54*f.W^2 := by
    have u := Rat.mul_pos f.ppos f.ppos
    unfold W;grind
  have u : 25*(2*f.r-3) < 54*(f.A 1)^2 := by
    apply small (Rat.mul_pos f.Npos f.Npos)
    have a : (f.A 1)^2*(f.N*f.N)=(f.r-1)^2 := by
      rw [←f.AA];grind
    have k := Rat.mul_le_mul_of_nonneg_right t (show 0≤f.N^2 by grind)
    have t1 := congrArg (fun z => z*f.N^2) h
    have t2 := congrArg (fun z : Rat => z^2) h
    dsimp only at t1 t2
    rw [Rat.mul_assoc 54,a]
    have eq : 2*(54*(f.r-1)^2 -25*(2*f.r-3)*(f.N*f.N)) =
        8*(f.N^2*f.N^2)-124*f.N^2+243 := by grind
    grind
  have v : 25*(2*f.r-3) < 54*(f.B 1)^2 := by
    obtain ⟨_,_,hb,hd,_⟩ := f.baseCross
    have e : f.A 1<f.B 1 := by
      apply small f.wpos
      have a := f.AA;have b := f.BB
      have h1 : 0 < f.A 1 := pos f.Npos _ (by grind)
      have z := Rat.mul_pos h1 f.ppos
      unfold W at *;grind
    have q0 : 0 < f.A 1 := pos f.Npos _ (by grind)
    have k1 := Rat.mul_lt_mul_of_pos_right e q0
    have k2 := Rat.mul_lt_mul_of_pos_left e (show 0<f.B 1 by grind)
    grind
  exact ⟨armBound f.Npos r4 ca u i hi,armBound f.wpos r4 cb v i hi⟩

theorem dFit (i : Nat) (hi : (i:Rat)+1 ≤ f.s) : f.p<f.D i ∧ f.D i<f.H := by
  have b := f.radD
  have q := f.psmall
  have u := Rat.mul_le_mul_of_nonneg_right q (Rat.le_of_lt f.ppos)
  have a := f.dBounds
  have subset (y : Rat) (hy : f.N<2*y) : 2*f.s-1<8*y^2 := by
    have u := Rat.mul_lt_mul_of_pos_left hy f.Npos
    have z := Rat.mul_lt_mul_of_pos_right hy (show 0<2*y by have := f.Npos;grind)
    have v := Rat.mul_le_mul_of_nonneg_right q (Rat.le_of_lt f.ppos)
    grind
  have low := bound (R:=f.s) f.dp (by grind : (0:Rat)<1) (d:=8)
    (show 1*(2*f.s-1)<8*(f.D 0)^2 by have := subset _ a.1.1;grind)
    (show 1*(2*f.s-3)<8*(f.D 1)^2 by have := subset _ a.2.1;grind) i (by grind)
  constructor
  · change 1*(2*(f.s-i)-1)<8*(f.D i)^2 at low
    have p : 0<f.D i := pos f.dp i (by grind)
    by_cases x : f.p<f.D i
    · exact x
    have t := Rat.mul_le_mul_of_nonneg_left (show f.D i≤f.p by grind) (Rat.le_of_lt p)
    have v := Rat.mul_le_mul_of_nonneg_right (show f.D i≤f.p by grind) (Rat.le_of_lt f.ppos)
    grind
  · clear low
    induction i using Nat.strongRecOn with
    | ind i ih =>
      match i with
      | 0 => exact a.1.2
      | 1 => exact a.2.2
      | j+2 =>
        rw [cast2] at hi
        have l := ih j (by omega) (by grind)
        have d : f.D (j+2)<f.D j := decreasing f.dp j (by grind)
        grind

def standard (n : Nat) (hn : 2≤n) : Frame :=
  let N : Rat := n
  let p : Rat := 1/(2*N)
  have h : 2≤N := Rat.natCast_le_natCast.mpr hn
  have g := Rat.div_mul_cancel (a:=(1:Rat)) (b:=2*N) (by grind)
  ⟨N,p,N*(N-p),N^2+p^2/2,h,by unfold p;grind,by unfold p;grind,by grind⟩

theorem fit {n : Nat} (hn : 2≤n) (ex : n ≠ 3) (i : Nat) :
    let q := standard n hn
    (i+2≤n*n → 1<q.A i ∧ 1<q.B i) ∧
    (i+1≤n*n → q.p<q.D i ∧ q.D i<q.H) := by
  intro q
  have qe : ((n*n:Nat):Rat) = q.N^2 := by rw [Rat.natCast_mul]; change q.N*q.N=_;grind
  constructor
  · intro hi
    by_cases sm : n=2
    · exact q.base2 i (by rw [sm] at hi;omega) (by change (n:Rat)=2;rw [sm];rfl)
    have big : (4:Rat)≤q.N := Rat.natCast_le_natCast.mpr (show 4≤n by omega)
    apply q.armFit big
    have h := q.rad
    by_cases u : i+2=n*n
    · have g := congrArg (fun j : Nat => (j:Rat)) u
      dsimp only at g;rw [cast2,qe] at g
      right;grind
    · have g := Rat.natCast_le_natCast.mpr (show i+2+1≤n*n by omega)
      rw [cast1,cast2,qe] at g
      left;grind
  · intro hi
    have g := Rat.natCast_le_natCast.mpr hi
    rw [cast1,qe] at g
    have h := q.radD;have p := Rat.mul_pos q.ppos q.ppos
    exact q.dFit i (by grind)
#print axioms fit
end Peel.Frame
