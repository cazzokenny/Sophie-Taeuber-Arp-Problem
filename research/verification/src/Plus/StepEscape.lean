import Plus.StepSecant
open Poly Peel
namespace Density05
set_option maxHeartbeats 1800000
variable {A B x y z a b c M δ : Rat}

theorem jump (s : Run A B x y z) (t : Run A B a b c) (w : x<a)
    (l : 1≤A) (m : A<B) (p : 0<M) (u : 2*M*δ=1) (v : a-x≤δ) :
    M<plus x y z a b c := by
  have n := s.x0;have k := t.x0
  have f := Rat.mul_pos (show 0<a-x by grind) (show 0<a+x by grind)
  have q := Rat.mul_le_mul_of_nonneg_left v (Rat.le_of_lt p)
  have r := Rat.mul_le_mul_of_nonneg_right q (show 0≤a+x by grind)
  rw [show M*δ*(a+x)=M*δ*a+M*δ*x by grind] at r
  have eq1 := congrArg (fun b : Rat => b*a) u
  have eq2 := congrArg (fun b : Rat => b*x) u
  dsimp only at eq1 eq2
  have g := Rat.mul_lt_mul_of_pos_left (s.bounds l m).2.2.2 k
  have := Rat.mul_pos (Rat.mul_pos n t.y0) t.z0
  unfold plus
  apply Peel.small (show 0<a^2-x^2 by grind)
  rw [Rat.div_mul_cancel (by grind)]
  grind

def Deep (I J : Int) (n : Nat) (x : Rat) :=
  ∃ a b c d, Grid I J a b c d ∧ (2:Int)^n∣d ∧ x=coord a d

theorem Deep.down {I J : Int} {n m : Nat} (h : Deep I J n x) (l : m≤n) : Deep I J m x := by
  obtain ⟨a,b,c,d,q,⟨w,e⟩,rfl⟩ := h
  exact ⟨a,b,c,d,q,⟨2^(n-m)*w,by rw [e,←Int.mul_assoc,←Int.pow_add,show m+(n-m)=n by omega]⟩,rfl⟩

theorem Deep.finite {I J : Int} {n : Nat} (h : Deep I J n x) :
    ∃ m, ∀ k, m≤k → ¬Deep I J k x := by
  obtain ⟨a,b,c,d,q,_,rfl⟩ := h
  refine ⟨d.natAbs,?_⟩
  rintro k u ⟨r,s,t,v,z,w,e⟩
  exact fresh q.pos z.pos z.ox u w e

theorem Deep.existsX {I J : Int} {n : Nat} (h : Deep I J n x) : ExistsX I J x := by
  obtain ⟨_,_,_,_,q,_,rfl⟩ := h
  exact q.realize

theorem separated {I J : Int} (l : 1≤(I:Rat)) (m : (I:Rat)<J) (p : 0<M) (u : 2*M*δ=1)
    (bounded : ∀ w : Rat, ExistsX I J w → w≤M)
    (s : ExistsX I J x) (t : ExistsX I J a) (v : a-x≤δ) : a≤x := by
  by_cases k : a≤x
  · exact k
  obtain ⟨y,z,h⟩ := s
  obtain ⟨b,c,g⟩ := t
  have e : Run I J x y z := ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  have f : Run I J a b c := ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2⟩
  have := jump e f (by grind) l m p u v
  have := bounded _ (e.plus f (by grind) l m)
  grind

theorem escape {I J : Int} (l : 1≤(I:Rat)) (m : (I:Rat)<J) (p : 0<M) (u : 2*M*δ=1)
    (bounded : ∀ w : Rat, ExistsX I J w → w≤M) (n : Nat) :
    ∃ k, ∀ x : Rat, Deep I J k x → n*δ<x := by
  induction n with
  | zero =>
    refine ⟨0,fun x h => ?_⟩
    obtain ⟨_,_,w,_⟩ := h.existsX
    simpa using w
  | succ n ih =>
    obtain ⟨k,r⟩ := ih
    by_cases h : ∃ x : Rat, Deep I J k x ∧ x≤(↑(n+1:Nat):Rat)*δ
    · obtain ⟨x,t,d⟩ := h
      obtain ⟨q,z⟩ := t.finite
      refine ⟨k+q,fun y b => ?_⟩
      have j := b.down (show k≤k+q by omega)
      have a := r _ t;have c := r _ j
      have ne : y≠x := fun eq => z _ (show q≤k+q by omega) (eq ▸ b)
      rw [Peel.cast1] at d ⊢
      by_cases g : (n+1:Rat)*δ<y
      · exact g
      have := separated l m p u bounded t.existsX j.existsX (by grind)
      have := separated l m p u bounded j.existsX t.existsX (by grind)
      grind
    exact ⟨k,fun x t => by by_cases z : (↑(n+1:Nat):Rat)*δ<x;exact z
                           exact False.elim (h ⟨x,t,by grind⟩)⟩

theorem unbounded {I J a b c d : Int} (l : 1≤(I:Rat)) (m : (I:Rat)<J)
    (h : Grid I J a b c d) (p : 0<M) : ∃ x, ExistsX I J x ∧ M<x := by
  by_cases w : ∃ x, ExistsX I J x ∧ M<x
  · exact w
  have bnd (x : Rat) (f : ExistsX I J x) : x≤M := by
    by_cases g : x≤M
    · exact g
    exact False.elim (w ⟨x,f,by grind⟩)
  have t : 0<2*M := by grind
  have e := Rat.mul_inv_cancel (2*M) (by grind)
  obtain ⟨n,q⟩ := reach (Rat.inv_pos.mpr t) M
  obtain ⟨k,f⟩ := escape l m p e bnd n
  obtain ⟨x,y,z,u,r,g⟩ := h.deep k
  have := f _ ⟨x,y,z,u,r,g,rfl⟩
  have := bnd _ r.realize
  grind
end Density05
