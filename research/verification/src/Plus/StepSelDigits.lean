import Plus.StepSelIntegral
open Poly Local05 Lean.Grind
namespace Sel05
namespace Z
set_option maxHeartbeats 1000000
variable {q : Nat} [Place q] {x y : Z q} {k n : Nat}
theorem level (q n : Nat) [Place q] : 0<M q n := by have := big q n;omega

theorem castInj {a b : Int} (e : (a:Z q)=(b:Z q)) : a=b := by
  apply sep (q:=q)
  intro n
  have r := valC q n a
  rw [e] at r
  exact r.symm.trans (valC _ _ _)

theorem valZero (q n : Nat) [Place q] : (0:Z q).res n=0 := by
  change (0:Int)%M q n=0
  simp

theorem nonzero (h : x≠0) : ∃ n, x.res n≠0 := by
  apply Classical.byContradiction;intro t
  apply h;apply ext;intro n
  rw [valZero,show x.res n=0 from Classical.byContradiction (fun u => t ⟨n,u⟩)]
  exact Cong.refl _ _ _

omit [Place q] in
theorem unitTest (x : Z q) : x.res 1=0 ↔ (q:Int)∣x.res 1 := by
  have t := x.normal 1
  rw [M,Int.pow_one] at t
  rw [Int.dvd_iff_emod_eq_zero,t]

omit [Place q] in
theorem bottom (x : Z q) : x.res 0=0 := by
  have h := x.normal 0;simpa [M] using h.symm

omit [Place q] in
theorem jump (x : Z q) (h : x.res k=0) (n : Nat) :
    M q k ∣ x.res (k+n) := by
  have v := x.compatible k (k+n) (by omega)
  unfold Cong at v
  rwa [h,Int.sub_zero] at v

theorem splitM (q k n : Nat) : M q (k+n)=M q k*M q n := Int.pow_add _ _ _

theorem divideLevel (x : Z q) (h : x.res k=0) :
    ∃ y : Z q, x=((M q k):Z q)*y := by
  let s (n : Nat) := x.res (k+n)/M q k
  have a (n : Nat) : M q k*s n=x.res (k+n) := Int.mul_ediv_cancel' (jump _ h _)
  have b (m n : Nat) (l : m≤n) : Cong q m (s n) (s m) := by
    apply Int.dvd_of_mul_dvd_mul_left (a:=M q k) (Int.ne_of_gt (level _ _))
    rw [←splitM,Int.mul_sub,a,a]
    exact x.compatible _ _ (by omega)
  refine ⟨ofSeq s b,?_⟩
  apply ext;intro n
  have u := (valM (M q k:Z q) (ofSeq s b) n).trans ((valC q n _).mul (wrap q n (s n)))
  rw [a] at u
  exact (x.compatible _ _ (by omega)).symm.trans u.symm

theorem discard (e : ((M q k):Z q)*y=0) : y=0 := by
  apply ext;intro n
  have g := (valM (M q k:Z q) y (k+n)).trans ((valC _ _ _).mul (.refl _ _ _))
  rw [e,valZero] at g
  have l := g.symm
  unfold Cong at l
  rw [Int.sub_zero,splitM] at l
  have w := Int.dvd_of_mul_dvd_mul_left (Int.ne_of_gt (level _ _)) l
  rw [valZero]
  exact (y.compatible n (k+n) (by omega)).symm.trans (by unfold Cong;simpa using w)

theorem first (x : Z q) (h : x≠0) :
    ∃ (k : Nat) (y : Z q), x=((M q k):Z q)*y ∧ y.res 1≠0 := by
  obtain ⟨n,t,g⟩ := Zig.minimum (nonzero h)
  cases n with
  | zero => exact False.elim (t (bottom x))
  | succ k =>
    have v : x.res k=0 := Classical.byContradiction (g k (by omega))
    obtain ⟨y,e⟩ := divideLevel _ v
    refine ⟨k,y,e,?_⟩
    intro u
    have w := (valM (M q k:Z q) y (k+1)).trans ((valC _ _ _).mul (.refl _ _ _))
    rw [←e] at w
    have l : M q (k+1)∣M q k*y.res (k+1) := by
      rw [splitM, Nat.add_comm k 1]
      exact Int.mul_dvd_mul_left _ (jump _ u k)
    have b := w.modEq
    rw [x.normal,Int.dvd_iff_emod_eq_zero.mp l] at b
    exact t b
end Z
end Sel05
