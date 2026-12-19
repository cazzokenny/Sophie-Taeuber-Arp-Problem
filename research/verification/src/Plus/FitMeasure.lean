import Plus.FitShape
open Contact Rect
namespace Fit20
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n : Nat} {d s k i j a b : Int} {e v : Box} {xs ys zs : List Box}
  {q C D : Poly.Box} {ps : List Poly.Box} {X Y x y h w : Rat}
open Split20 Poly.Edge
variable {g : I} {top : Bool} {idx : choices m}

structure Scale (p : Nat) (d s k : Int) : Prop where
  pos : 0<d
  leg : 0<k
  less : k<s
  hex : Peel.sc d (p:Rat) s
  short : Peel.sc d 2 k

theorem make (u : 0<d) (v : 2<p) : Scale p d (p*d) (2*d) := by
  have h := Int.mul_lt_mul_of_pos_right (show 2<(p:Int) by omega) u
  refine ⟨u,by omega,h,?_,?_⟩ <;> simp [Peel.sc,Rat.intCast_mul,Rat.intCast_natCast]

def measured (p : Nat) (d s : Int) (e : Box) (q : Poly.Box) :=
  q.ok ∧ (p:Int)*q.area=6*s^2 ∧ ∃ c,Peel.key d q=Peel.shape e.w e.h c

variable (U : Scale p d s k)
include U
theorem Scale.outer : Peel.sc d (side p) (s+k) := U.hex.add U.short
theorem Scale.across (r : p=3*m+2) : Peel.sc d ((3*m:Nat):Rat) (s-k) := by
  have t := U.hex.sub U.short
  have y : (p:Rat)-2=((3*m:Nat):Rat) := by
    have a := Rat.natCast_inj.mpr r
    rw [Rat.natCast_add,show ((2:Nat):Rat)=2 by decide] at a;grind
  rw [y] at t;exact t

theorem measure (h : scaled d e g) (f : cut q g i) (y : Peel.sc d x i)
    (o : 2*e.w*e.h-x^2=2*amount p) : measured p d s e q := by
  refine ⟨f.1,?_,x,key U.pos h y f⟩
  have a : Peel.sc d e.w g.w := h.2.1.sub h.1
  have b : Peel.sc d e.h g.h := h.2.2.2.sub h.2.2.1
  have c := U.hex
  have t := f.2.2.2.2
  rw [t]
  apply Rat.intCast_inj.mp
  unfold amount at o
  unfold Peel.sc at a b c y
  simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat,Rat.intCast_pow,
    Rat.intCast_natCast,a,b,c,y]
  have r := congrArg (fun z => z*(p:Rat)*(d:Rat)^2) o
  dsimp only at r;grind

theorem plainMeasure (h : scaled d e g) (f : cut q g 0) (o : e.w*e.h=amount p) :
    measured p d s e q ∧ para q :=
  ⟨measure U h f (Peel.zero d) (by grind),plain f⟩

theorem normalMeasure (h : scaled d e g) (f : normal (side p) (amount p) e) :
    measured p d s e (mid s g) ∧ para (mid s g) := by
  obtain ⟨⟨_,l,_,_,m,_⟩,a,b,c⟩ := f
  have o := U.hex
  unfold Split20.side at a b
  apply plainMeasure U h _ c
  exact midForm (h.1.lt h.2.1 U.pos l) (h.2.2.1.lt h.2.2.2 U.pos m)
    ((le U.pos (h.2.2.2.sub h.1) o).mp (by grind)) ((le U.pos (h.2.1.sub h.2.2.1) o).mp (by grind))

theorem upperMeasure (h : scaled d e g) (f : upper (side p) (amount p) e) :
    measured p d s e (mid s g) ∧ ¬para (mid s g) ∧ Poly.sides (mid s g)=5 ∧ northEnd s k (mid s g) := by
  obtain ⟨_,z,t,a,b,c,m⟩ := f
  have o := U.hex
  unfold Split20.side at c
  have l : g.l=0 := Rat.intCast_inj.mp (h.1.trans (by rw [z];exact (Peel.zero d).symm))
  have y : g.t=s+k := Rat.intCast_inj.mp (h.2.2.2.trans (by rw [t];exact U.outer.symm))
  obtain ⟨i,j⟩ := northForm U.leg (U.short.lt (h.2.1.sub h.1) U.pos a)
    (U.short.lt (h.2.2.2.sub h.2.2.1) U.pos b) l y
    ((le U.pos (h.2.1.sub h.2.2.1) o).mp (by grind))
  obtain ⟨v,w⟩ := five U.leg i (.inl j)
  exact ⟨measure U h i U.short (by grind),v,w,j⟩

theorem lowerMeasure (h : scaled d e g) (f : lower (side p) (amount p) e) :
    measured p d s e (mid s g) ∧ ¬para (mid s g) ∧ Poly.sides (mid s g)=5 ∧ southEnd s k (mid s g) := by
  obtain ⟨_,z,t,a,b,c,m⟩ := f
  have o := U.hex
  unfold Split20.side at c
  have l : g.b=0 := Rat.intCast_inj.mp (h.2.2.1.trans (by rw [z];exact (Peel.zero d).symm))
  have y : g.r=s+k := Rat.intCast_inj.mp (h.2.1.trans (by rw [t];exact U.outer.symm))
  obtain ⟨i,j⟩ := southForm U.leg (U.short.lt (h.2.1.sub h.1) U.pos a)
    (U.short.lt (h.2.2.2.sub h.2.2.1) U.pos b) l y
    ((le U.pos (h.2.2.2.sub h.1) o).mp (by grind))
  obtain ⟨v,w⟩ := five U.leg i (.inr j)
  exact ⟨measure U h i U.short (by grind),v,w,j⟩
end Fit20
