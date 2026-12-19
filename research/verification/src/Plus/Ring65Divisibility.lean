import Plus.Ring65Registry
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}
variable {A B C D₀ G X Y Z : Int} {p₀ : Nat}
def factor (k : Nat) : Nat := if k=10 then 5 else k

theorem indexFactor (u : Narrow04.Index k) :
    IsPrime (factor k) ∧ (factor k∣k) ∧ k<5*factor k ∧ ¬(factor k:Int)∣6 := by
  rcases u with rfl|rfl|rfl|rfl
  · exact ⟨Narrow04.p5,by decide⟩
  · exact ⟨p11,by decide⟩
  · exact ⟨p13,by decide⟩
  exact ⟨p17,by decide⟩

theorem powerFactor (h : IsPrime p₀) (m : (p₀:Int)∣X^k) : (p₀:Int)∣X := by
  by_cases e : (p₀:Int)∣X
  · exact e
  exfalso
  induction k with
  | zero =>
    rw [Int.pow_zero] at m
    have := Int.le_of_dvd (show (0:Int)<1 by decide) m
    have := h.1;omega
  | succ n ih => rw [Int.pow_succ,Int.mul_comm] at m;exact ih (Zig.remove h e m)

theorem dividesWeight (u : Narrow04.Index k) (o : ¬(factor k:Int)∣s)
    (h : Fee s k p₀ A) : factor k ∣ p₀ := by
  obtain ⟨p,i,_,m⟩ := indexFactor u
  have t : (factor k:Int)∣ 6*p₀*s^2 := by
    rw [←h.2.2];exact Int.dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr i)
  rw [Int.mul_comm] at t
  have w := Zig.remove p (fun z => o (powerFactor p z)) t
  exact Int.natCast_dvd_natCast.mp (Zig.remove p m w)

theorem scaleDvd (u : Narrow04.Index k) (h : Balance s k G A B C D₀) :
    (factor k:Int)∣s := by
  obtain ⟨i,j,l,m,n,t,a,b,c,d,e⟩ := h
  apply Classical.byContradiction
  intro w
  have pos {i : Nat} {q : Int} (z : Fee s k i q) : factor k≤i :=
    Nat.le_of_dvd z.1 (dividesWeight u w z)
  have := (indexFactor u).2.2.1
  have := pos a;have := pos b;have := pos c;have := pos d;have := pos e
  omega

theorem areaDvd (u : Narrow04.Index k) (d : (factor k:Int)∣s) (h : Fee s k p₀ A) :
    (factor k:Int)∣A := by
  have f : (k:Int)∣(6*(factor k:Int)) := by
    rcases u with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨t,rfl⟩ := d
  obtain ⟨x,m⟩ := f
  have l : 0<(k:Int) := by rcases u with rfl|rfl|rfl|rfl <;> decide
  have e := h.2.2
  refine ⟨x*p₀*t^2,Int.eq_of_mul_eq_mul_left (show (k:Int)≠0 by omega) ?_⟩
  rw [e]
  rw [show 6*(p₀:Int)*((factor k:Int)*t)^2=6*factor k*(factor k*(p₀*t^2)) by grind,m]
  grind

theorem allDvd (u : Narrow04.Index k) (h : Balance s k G A B C D₀) :
    (factor k:Int)∣s ∧ (factor k:Int)∣A ∧ (factor k:Int)∣B ∧
      (factor k:Int)∣C ∧ (factor k:Int)∣D₀ := by
  have r := scaleDvd u h
  obtain ⟨_,_,_,_,_,_,_,a,b,c,d⟩ := h
  exact ⟨r,areaDvd u r a,areaDvd u r b,areaDvd u r c,areaDvd u r d⟩
#print axioms allDvd

end Ring65
