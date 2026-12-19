import Plus.RectRetile
open Poly Contact Peel
namespace Rect.Census
open Input
set_option maxHeartbeats 2900000
set_option maxRecDepth 5500

/-- Five simultaneous positions. The first component gives the coordinates
of the missing rectangle before exchanging axes. The predicate prescribed
names four more rectangles, the residual length and every cumulative count. -/
theorem theoremA (r : Input) (k : r∈data) (ts : List Box) (ss : List Skew)
    (h : Retile (r.Y/r.X) r.s r.t r.u r.v ts ss) :
    ss=[] ∧ ∃ xs, ts.Perm (gap r.u r.s r.t::xs) ∧
        prescribed U0 V0 (if r.firstX then xs else xs.map Box.flip) := by
  obtain ⟨_,tab,f,g⟩ := parameters
  have w := List.all_eq_true.mp tab r k
  unfold Input.check at w
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,a,b,m,j,cp,l⟩ := of_decide_eq_true w
  obtain ⟨e,q⟩ := reduce a b m j h
  have regularV : O P0 r.v := ⟨r.v.den,r.v.den_pos,cp,_,O.reduced _⟩
  have outside : ¬O P0 r.t := fun z => integralDen _ z l
  obtain ⟨xs,p,n⟩ := q.force Thin.Cert.primeP (by decide) regularV outside
  refine ⟨e,xs,p,?_⟩
  cases z : r.firstX
  · simp only [Input.u,Input.v,z,Bool.false_eq_true,if_false] at n
    exact census n.flip f g
  · simp only [Input.u,Input.v,z,if_true] at n
    exact census n f g
#print axioms theoremA
end Rect.Census
