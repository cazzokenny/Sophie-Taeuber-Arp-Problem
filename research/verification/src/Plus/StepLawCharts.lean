import Plus.StepLawProject
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 2100000
variable {q n : Nat} {d e f i j x y z t : Int}

def Branch (q : Nat) (d e f : Int) :=
  ((q:Int)∣d ∨ (q:Int)∣e ∨ (q:Int)∣f) ∧
  ¬(q:Int)^2∣d ∧ ¬(q:Int)^2∣e ∧ ¬(q:Int)^2∣f

theorem poleUnits (h : IsPrime q) (u : Branch q d e f)
    (w : ¬(q:Int)∣x ∨ ¬(q:Int)∣y ∨ ¬(q:Int)∣z)
    (a : (q:Int)^2∣d*x^2-e*y^2) (b : (q:Int)^2∣d*x^2-f*z^2) :
    ((q:Int)∣d ∧ (q:Int)∣e ∧ (q:Int)∣f) ∧ (¬(q:Int)∣x ∧ ¬(q:Int)∣y ∧ ¬(q:Int)∣z) := by
  obtain ⟨v,l,m,n⟩ := u
  have tr {r s t : Int} (k : t∣r-s) : t∣r ↔ t∣s :=
    ⟨fun j => Zig.viaD (Int.dvd_sub j k) (by grind),fun j => Zig.viaD (Int.dvd_add k j) (by grind)⟩
  have c := tr (Int.dvd_trans (baseDiv (by decide : 0<2)) a)
  have g := tr (Int.dvd_trans (baseDiv (by decide : 0<2)) b)
  have r : (q:Int)∣d*x^2 := by
    rcases v with v|v|v
    · exact Int.dvd_mul_of_dvd_left v
    · exact c.mpr (Int.dvd_mul_of_dvd_left v)
    exact g.mpr (Int.dvd_mul_of_dvd_left v)
  have ⟨p₁,e₁⟩ := twoLevels h l r
  have ⟨p₂,e₂⟩ := twoLevels h m (c.mp r)
  have ⟨p₃,e₃⟩ := twoLevels h n (g.mp r)
  have t₁ := p₁.symm.trans ((tr a).trans p₂)
  have t₂ := p₁.symm.trans ((tr b).trans p₃)
  have X : ¬(q:Int)∣x := by intro j;exact w.elim (· j) (fun k => k.elim (· (t₁.mp j)) (· (t₂.mp j)))
  have Y := mt t₁.mpr X
  have Z := mt t₂.mpr X
  exact ⟨⟨e₁ X,e₂ Y,e₃ Z⟩,X,Y,Z⟩

theorem charts (h : IsPrime q) (u : Branch q d e f) :
    Projective q d e f i j ↔ AtPole q d e f i j ∨ Affine q d e f i j := by
  refine ⟨?_,fun e => e.elim projectPole (projectAffine h)⟩
  intro l
  by_cases found : Affine q d e f i j
  · exact .inr found
  left
  obtain ⟨m,h₀⟩ := Classical.not_forall.mp (show ¬∀ n,FitsMod q n d e f i j from found)
  have big (n : Nat) := l (n+m+2)
  have piece (n : Nat) : ∃ r x y z : Int, ((q:Int)∣d ∧ (q:Int)∣e ∧ (q:Int)∣f) ∧
      (¬(q:Int)∣x ∧ ¬(q:Int)∣y ∧ ¬(q:Int)∣z) ∧ Equations q n d e f i j (q*r) x y z := by
    obtain ⟨t,x,y,z,w,g⟩ := big n
    have cut (k : Nat) (a : k≤n+m+2) : Equations q k d e f i j t x y z :=
      ⟨Int.dvd_trans (powerDiv _ a) g.1,Int.dvd_trans (powerDiv _ a) g.2⟩
    have b : (q:Int)∣t := Classical.byContradiction (fun v => h₀ (dehom h v (cut m (by omega))))
    obtain ⟨r,rfl⟩ := b
    have a := poleUnits h u (w.resolve_left (fun v => v ⟨r,rfl⟩))
      (dropShift (by omega) (Int.dvd_mul_right _ _) g.1)
      (dropShift (by omega) (Int.dvd_mul_right _ _) g.2)
    exact ⟨r,x,y,z,a.1,a.2,cut n (by omega)⟩
  obtain ⟨_,_,_,_,⟨a,b,c⟩,_⟩ := piece 0
  refine ⟨a,b,c,fun n => ?_⟩
  obtain ⟨r,x,y,z,_,v⟩ := piece n
  exact ⟨r,x,y,z,v⟩
end Local05
