import Plus.SixBound
open Poly Junction Peel Few HalfNet Mixed
namespace SixTiles
set_option maxHeartbeats 5000000

/-- In the equality case the difference of scaled support vectors is a translation. -/
theorem flat {H v : Six Rat} {s D : Rat}
    (a : area H=D^2) (b : area v=s^2) (c : form H v=D*s) :
    kernel (minus s D H v) := by
  have h := key H v
  rw [a,b,c] at h
  have t : (s*sum H-D*sum v)^2=0 := by
    have := Lean.Grind.OrderedRing.sq_nonneg (a:=s*sum H-D*sum v)
    have w : (s*sum H-D*sum v)^2 ≤ 0 := by grind
    exact Rat.le_antisymm w this
  have u : s*sum H-D*sum v=0 := by
    have q := Rat.mul_eq_zero.mp (show (s*sum H-D*sum v)*(s*sum H-D*sum v)=0 by grind)
    grind
  apply zeroCase
  · rw [sumMinus,u]
  rw [polarized,a,b,c]
  grind

theorem sameShape {H v w : Six Rat} {s D : Rat} (d : 0<D)
    (u : kernel (minus s D H v)) (z : kernel (minus s D H w)) :
    kernel (minus 1 1 v w) := by
  have q : ∀ i : Rat, D*i=0 → i=0 := by
    intro i k
    have := Rat.mul_eq_zero.mp k
    grind
  simp only [kernel,minus] at *
  have z0 : ∀ {i j : Rat}, i-j=0 → i=j := by intros;grind
  refine ⟨?_,?_,?_,?_⟩
  all_goals apply z0;apply q;grind

theorem congruentOf {p q : Box} (u : kernel (minus 1 1 (support p) (support q))) :
    Cong p q := by
  cases p;cases q
  simp only [kernel,minus,support,Rat.one_mul,←Rat.intCast_neg,←Rat.intCast_sub,
      Rat.intCast_inj] at u
  rename_i a b c d e f i j k l m n
  let p : Box := ⟨a,b,c,d,e,f⟩
  let q : Box := ⟨i,j,k,l,m,n⟩
  have w : move p (q.a-p.a) (q.c-p.c)=q := by
    simp only [p,q,move,Box.mk.injEq];omega
  have l := Cong.move p (q.a-p.a) (q.c-p.c)
  rw [w] at l
  exact l

def charge (p : Box) (a b c d e f : Int) :=
   a*p.b + b*p.f + c*p.d - d*p.a - e*p.e - f*p.c

theorem rigidity {s : Int} {p q : Box} (u : Tile s p) (z : Tile s q)
    (a b c d e f D : Int) (d0 : 0<D) (x : a+b=d+e ∧ b+c=e+f) (r : size b c d e f=D^2)
    (w : charge p a b c d e f=D*s) (y : charge q a b c d e f=D*s) : Cong p q := by
  have ca : (a:Rat)+b=(d:Rat)+e := by
    simp only [←Rat.intCast_add,Rat.intCast_inj];omega
  have cb : (b:Rat)+c=(e:Rat)+f := by
    simp only [←Rat.intCast_add,Rat.intCast_inj];omega
  have cs : C (model b c d e) = ⟨a,b,c,d,e,f⟩ := by
    simp only [model,C,Six.mk.injEq];grind
  have ar : area (model b c d e)=(D:Rat)^2 := by
    rw [←Rat.intCast_pow,←r]
    unfold area form;rw [cs]
    simp only [model,dot,size,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul];grind
  have rel : ∀ t : Box, Tile s t → charge t a b c d e f=D*s →
      kernel (minus (s:Rat) (D:Rat) (model b c d e) (support t)) := by
    intro t v m
    apply flat ar
    · rw [areaEq,v.area,Rat.intCast_pow]
    unfold form;rw [cs]
    have k := congrArg (fun x : Int => (x:Rat)) m
    simp only [charge,dot,support,Rat.intCast_sub,Rat.intCast_add,Rat.intCast_mul] at *
    grind
  exact congruentOf (sameShape (Rat.intCast_pos.mpr d0) (rel p u w) (rel q z y))

theorem Table.distinct {s : Int} {a b c d e f : Box} (g : Table s a b c d e f) :
    ¬Cong a b := (List.pairwise_cons.mp g.part.unique).1 b (by simp)
end SixTiles
