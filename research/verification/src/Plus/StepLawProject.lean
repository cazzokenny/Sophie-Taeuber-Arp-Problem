import Plus.StepLawCards
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 2600000
variable {q n : Nat} {d e f i j x y z t : Int}

/-- Primitive solutions of the two homogeneous quadrics at all precisions. -/
def Equations (q n : Nat) (d e f i j t x y z : Int) :=
  (q:Int)^n ∣ d*x^2+i*t^2-e*y^2 ∧ (q:Int)^n ∣ d*x^2+(i+j)*t^2-f*z^2
def Projective (q : Nat) (d e f i j : Int) :=
  ∀ n, ∃ t x y z : Int, (¬(q:Int)∣t ∨ ¬(q:Int)∣x ∨ ¬(q:Int)∣y ∨ ¬(q:Int)∣z) ∧
    Equations q n d e f i j t x y z
def AtPole (q : Nat) (d e f i j : Int) :=
  (q:Int)∣d ∧ (q:Int)∣e ∧ (q:Int)∣f ∧
  ∀ n, ∃ r x y z : Int, (¬(q:Int)∣x ∧ ¬(q:Int)∣y ∧ ¬(q:Int)∣z) ∧
    Equations q n d e f i j (q*r) x y z

theorem projectAffine (h : IsPrime q) (g : Affine q d e f i j) :
    Projective q d e f i j := by
  intro n
  obtain ⟨X,x,y,z,a,b,c⟩ := g n
  have := h.1
  exact ⟨1,x,y,z,.inl (smallUnit (by decide) (by omega)),
    Zig.viaD (Int.dvd_sub b a) (by grind),Zig.viaD (Int.dvd_sub c a) (by grind)⟩

theorem projectPole (g : AtPole q d e f i j) : Projective q d e f i j := by
  intro n
  obtain ⟨r,x,y,z,u,l⟩ := g.2.2.2 n
  exact ⟨q*r,x,y,z,.inr (.inl u.1),l⟩

theorem dehom (h : IsPrime q) (u : ¬(q:Int)∣t)
    (g : Equations q n d e f i j t x y z) : FitsMod q n d e f i j := by
  obtain ⟨v,k⟩ := inversePower h u n
  have a := Int.dvd_mul_of_dvd_left (c:=t*v+1) k
  refine ⟨d*(x*v)^2,x*v,y*v,z*v,by simp,?_,?_⟩
  · exact Zig.viaD (Int.dvd_sub (Int.dvd_mul_of_dvd_left (c:=v^2) g.1)
      (Int.dvd_mul_of_dvd_left (c:=i) a)) (by grind)
  exact Zig.viaD (Int.dvd_sub (Int.dvd_mul_of_dvd_left (c:=v^2) g.2)
    (Int.dvd_mul_of_dvd_left (c:=i+j) a)) (by grind)

theorem dropShift (k : 2≤n) (u : (q:Int)∣t)
    (h : (q:Int)^n∣d*x^2+i*t^2-e*y^2) : (q:Int)^2∣d*x^2-e*y^2 := by
  obtain ⟨r,rfl⟩ := u
  exact Zig.viaD (Int.dvd_sub (Int.dvd_trans (powerDiv _ k) h)
    (Int.dvd_mul_right ((q:Int)^2) (i*r^2))) (by grind)

theorem twoLevels (h : IsPrime q) (a : ¬(q:Int)^2∣d)
    (b : (q:Int)∣d*x^2) : ((q:Int)^2∣d*x^2 ↔ (q:Int)∣x) ∧ (¬(q:Int)∣x → (q:Int)∣d) := by
  have g : ¬(q:Int)∣x → (q:Int)∣d := by
    intro u
    rw [show d*x^2=x*(x*d) by grind] at b
    exact Zig.remove h u (Zig.remove h u b)
  refine ⟨⟨?_,?_⟩,g⟩
  · intro m
    apply Classical.byContradiction
    intro w
    obtain ⟨l,rfl⟩ := g w
    obtain ⟨s,v⟩ := m
    have := h.1
    have r : l*x^2=q*s := Int.eq_of_mul_eq_mul_left (show (q:Int)≠0 by omega) (by grind)
    have z : (q:Int)∣x*(x*l) := ⟨s,by grind⟩
    obtain ⟨k,e⟩ := Zig.remove h w (Zig.remove h w z)
    exact a ⟨k,by grind⟩
  rintro ⟨r,rfl⟩;exact ⟨d*r^2,by grind⟩
end Local05
