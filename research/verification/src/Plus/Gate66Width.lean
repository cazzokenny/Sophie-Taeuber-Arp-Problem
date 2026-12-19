import Plus.Gate66Batch
open Ring65
namespace Gate66
set_option maxHeartbeats 1000000

theorem fixWidth {k : Nat} {s a b c d m n : Int} {w : Five} {t : Shape} {z : Flags}
    (u : 0<s) (f : (evaluateFive t z s a b c d).assign s k w) (r : (d-b)*n=s*m) :
    2*(k:Int)*m*n*(c-a)=(6*w.center*n^2-(k:Int)*delta t*m^2)*s := by
  have e := f.1.2.2
  rw [amount] at e
  apply Int.eq_of_mul_eq_mul_right (by omega : s≠0)
  have z1 : (k:Int)*(2*n*(c-a)+delta t*((d-b)*n))*((d-b)*n)=
      n^2*((k:Int)*((2*(c-a)+delta t*(d-b))*(d-b))) := by grind
  rw [r,e] at z1
  grind

theorem topPositive {k : Nat} {s x m n : Int} {w : Five} {z : Flags}
    (h : Good k w .T3 z x s) (e : x*n=s*m)
    (h1 : 0 < 2*(k:Int)*m*n) (h2 : 6*(w.center:Int)*n^2-(k:Int)*1*m^2≤0) :
    False := by
  obtain ⟨a,b,c,d,rfl,cell,f⟩ := h
  have p := (heightBounds cell).1
  have r := fixWidth p f e
  have v := Int.mul_pos h1 (Int.sub_pos.mpr cell.1.1)
  rw [r] at v
  exact (Int.not_le_of_gt v) (Int.mul_nonpos_of_nonpos_of_nonneg h2 (Int.le_of_lt p))

theorem relationFalse {s v c : Int} {n : Nat}
    (p : 0<s) (q : c≠0) (u : v≠0) (h : c*s^n*v=0) : False := by
  have t : s^n≠0 := by
    clear h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.pow_succ]
      exact Int.mul_ne_zero ih (by omega)
  exact Int.mul_ne_zero (Int.mul_ne_zero q t) u h
#print axioms fixWidth
end Gate66
