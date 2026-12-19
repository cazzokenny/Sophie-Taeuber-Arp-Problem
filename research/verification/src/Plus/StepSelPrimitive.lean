import Plus.StepSelQuadrics
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000

variable {q n : Nat} {d e f i j : Int} {R : Type} [CommRing R]
def stretch (a : R) (v : Four R) : Four R := ⟨a*v.t,a*v.x,a*v.y,a*v.z⟩

theorem shrink [Domain R] {w : Four R} {a : R} (h : a≠0) (g : Fits d e f i j (stretch a w)) :
    Fits d e f i j w := by
  unfold Fits stretch at *
  constructor <;> apply cancel (Domain.prod h h) <;> grind

theorem integralToProject [Place q] {w : Four (Z q)}
    (a : UnitOne q (residues w 1)) (b : Fits d e f i j w) : Projective q d e f i j := by
  intro m
  let n := m+1
  have u (x : Z q) (h : ¬(q:Int)∣x.res 1) : ¬(q:Int)∣x.res n := by
    intro t
    have z := x.compatible 1 n (by unfold n;omega)
    unfold Cong at z;rw [M,Int.pow_one] at z
    exact h (Zig.viaD (Int.dvd_sub t z) (by grind))
  have v : UnitOne q (residues w n) :=
    a.imp (u w.t) (Or.imp (u w.x) (Or.imp (u w.y) (u w.z)))
  have t : Close q n (residues w n) (residues w n) :=
    ⟨.refl _ _ _,.refl _ _ _,.refl _ _ _,.refl _ _ _⟩
  have z : ModSol q n d e f i j (residues w n) := (bridge t).mpr (by
    rw [b.1,b.2];exact ⟨.refl _ _ _,.refl _ _ _⟩)
  have l : m≤n := Nat.le_succ _
  exact ⟨_,_,_,_,v,Int.dvd_trans (powerDiv _ l) z.1,Int.dvd_trans (powerDiv _ l) z.2⟩

def Vanish (w : Four (Z q)) (k : Nat) :=
  w.t.res k=0 ∧ w.x.res k=0 ∧ w.y.res k=0 ∧ w.z.res k=0

theorem leastLevel [Place q] {w : Four (Z q)} (g : Live w) :
    ∃ k,Vanish w k ∧ ¬Vanish w (k+1) := by
  have a : ∃ n, ¬Vanish w n := by
    rcases g with v|v|v|v <;> obtain ⟨n,h⟩ := Z.nonzero v <;>
      exact ⟨n,fun t => h (by unfold Vanish at t;grind)⟩
  obtain ⟨n,t,g⟩ := Zig.minimum a
  cases n with
  | zero => exact False.elim (t ⟨Z.bottom _,Z.bottom _,Z.bottom _,Z.bottom _⟩)
  | succ k => exact ⟨k,Classical.byContradiction (g k (by omega)),t⟩

theorem integralIff (q : Nat) [Place q] :
    HasPoint (Z q) d e f i j ↔ Projective q d e f i j := by
  constructor
  · rintro ⟨w,h,l⟩
    obtain ⟨k,⟨t,x,y,z⟩,g⟩ := leastLevel h
    obtain ⟨a,A⟩ := Z.divideLevel _ t
    obtain ⟨b,B⟩ := Z.divideLevel _ x
    obtain ⟨c,C⟩ := Z.divideLevel _ y
    obtain ⟨r,D⟩ := Z.divideLevel _ z
    let v : Four (Z q) := ⟨a,b,c,r⟩
    have e₁ : w=stretch (M q k:Z q) v := by cases w;simp_all only [stretch,v]
    have nz : (M q k:Z q)≠0 := by
      intro e
      have := Z.castInj (b:=0) e
      have := Z.level q k;omega
    rw [e₁] at l
    refine integralToProject (w:=v) ?_ (shrink nz l)
    have nextLevel (u : Z q) (s : (q:Int)∣u.res 1) :
        (((M q k):Z q)*u).res (k+1)=0 := by
      have f := (Z.valM (M q k:Z q) u (k+1)).trans ((Z.valC _ _ _).mul (.refl _ _ _))
      have p : M q (k+1)∣M q k*u.res (k+1) := by
        rw [Z.splitM,Nat.add_comm k 1]
        exact Int.mul_dvd_mul_left _ (Z.jump _ ((Z.unitTest _).mpr s) k)
      have b := f.modEq
      rwa [Z.normal,Int.dvd_iff_emod_eq_zero.mp p] at b
    apply Classical.byContradiction
    intro m
    unfold UnitOne at m
    apply g
    unfold Vanish;rw [A,B,C,D]
    refine ⟨nextLevel _ ?_,nextLevel _ ?_,nextLevel _ ?_,nextLevel _ ?_⟩ <;>
      apply Classical.byContradiction <;> intro s <;> apply m <;>
      first | exact .inl s | exact .inr (.inl s) | exact .inr (.inr (.inl s)) | exact .inr (.inr (.inr s))
  intro h
  obtain ⟨w,l,u⟩ := projectToIntegral q h
  have r (a : Z q) (k : ¬(q:Int)∣a.res 1) : a≠0 :=
    fun e => k (by rw [e,Z.valZero];exact Int.dvd_zero _)
  exact ⟨w,l.imp (r w.t) (Or.imp (r w.x) (Or.imp (r w.y) (r w.z))),u⟩
end Sel05
