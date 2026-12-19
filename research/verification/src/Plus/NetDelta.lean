import Plus.NetAxis
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {s a b e f : Int} {k : Nat} {ps : List Box} {F : Gates} {x y z : V} {i j : D}

def wedge (a b e : Int) : Box := ⟨a,e,b,b+e-a,a+b,e+b⟩
theorem wedgePaid (g : Meter s k F) (u : Deep (hex s) ⟨a,b⟩)
    (v : Deep (hex s) ⟨e,b⟩) (w : Deep (hex s) ⟨a,f⟩)
    (i : Wall F ⟨a,b⟩ E ⟨e,b⟩) (j : Wall F ⟨e,b⟩ L ⟨a,f⟩)
    (l : Wall F ⟨a,f⟩ S ⟨a,b⟩) : Price s k (wedge a b e) := by
  have m : a<e := i.1.2
  have n : e+b=a+f := j.1.1
  simp only [Deep,hex,V.z] at u v w
  apply byCuts g _ _ (fun t => a≤t.x ∧ b≤t.y ∧ t.z<e+b)
  · intro t;have := t.low;have := t.high;simp only [wedge,Box.has,hex];omega
  · intro x h;have := connecting i h;simp only [A,B,nxt,rev];omega
  · intro x h
    have y : ¬(x.x=a ∧ b≤x.y ∧ x.y<f) := by
      intro t;apply (l.back g.loc).2 x _ _ h <;>
        cases x <;> simp only [ahead,toward,V.mk.injEq,rev] at * <;> omega
    simp only [A,B,nxt,rev];omega
  · intro x h
    have y : ¬(x.z=e+b ∧ a≤x.x ∧ x.x<e) := by
      intro t;apply (j.back g.loc).2 x _ _ h <;>
        cases x <;> simp only [ahead,toward,V.mk.injEq,rev,V.z] at * <;> omega
    simp only [A,B,nxt,rev,V.z] at y ⊢;omega
  · simp only [wedge,Box.ok];omega
  intro t;have := congrArg Box.a t;simp only [wedge,hex] at this;omega

theorem noWedge (g : Meter s k F) (p : IsPrime k) (m : 11≤k)
    (u : Deep (hex s) x) (v : Deep (hex s) y) (w : Deep (hex s) z)
    (i : Wall F x E y) (j : Wall F y L z) (l : Wall F z S x) : False := by
  obtain ⟨a,b⟩ := x;obtain ⟨e,c⟩ := y;obtain ⟨t,f⟩ := z
  have eq : b=c := i.1.1;subst c
  have eq : t=a := l.1.1;subst t
  have h := wedgePaid g u v w i j l
  have lo := Rat.intCast_pos.mpr g.pos
  let r := ((e-a:Int):Rat)/s
  have e1 : r*s=((e-a:Int):Rat) := Rat.div_mul_cancel (by grind)
  have pos : 0<r := by
    apply Peel.small lo;rw [e1];have := Rat.intCast_pos.mpr (show 0<e-a by have t : a<e := i.1.2;omega)
    grind
  have eq : r^2*(s*(s:Rat))=((wedge a b e).area:Rat) := by
    rw [show (wedge a b e).area=(e-a)^2 by simp only [wedge,Box.area];grind,Rat.intCast_pow,←e1]
    grind
  obtain ⟨x,b1,b2,b3⟩ := Trident.toFee lo eq h
  exact Trap.noTriangle p m ⟨x,r,b1,b2,pos,b3⟩

theorem triangleDirs (i : toward x E y) (l : toward y d z) (r : toward z j x)
    (h : rev E≠d) (w : rev j≠E) : (d=L ∧ j=S) ∨ (d=S ∧ j=L) := by
  cases d <;> cases j <;> simp [toward,rev,V.z] at * <;> omega

theorem noDelta (p : IsPrime k) (m : 11≤k) (d : D) :
    ∀{F : Gates} {x y z : V} {i j : D},Meter s k F →
    Deep (hex s) x → Deep (hex s) y → Deep (hex s) z →
    Wall F x d y → Wall F y i z → Wall F z j x → rev d≠i → rev j≠d → False := by
  induction d using fromEast with
  | h =>
    intro F x y z i j g u v w t l r h e
    rcases triangleDirs t.1 l.1 r.1 h e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact noWedge g p m u v w t l r
    exact noWedge g.neg p m (dneg v) (dneg u) (dneg w) (t.back g.loc).neg
      (r.back g.loc).neg (l.back g.loc).neg
  | t d ih =>
    intro F x y z i j g u v w t l r h e
    apply ih g.rot (dspin u) (dspin v) (dspin w) t.rot l.rot r.rot <;>
      rw [commute] <;> intro q <;> have := congrArg prev q <;> simp only [pn] at this <;> contradiction

end Net45
