import Plus.StepQuadBands
import Plus.RayRegion
open Poly HalfNet Junction Few
namespace Quad05
open HalfNet.D
set_option maxHeartbeats 3000000
variable {ps : List Box} {v w u : V} {P p q r : Box} {d e : D}

variable {s : Int} {k : Nat} {F : Cell → Nat}

theorem webOf (g : Part s k P ps) : Web P ps := by
  refine ⟨g.ok,?_,?_,?_⟩
  · intro p m
    exact coordinates (g.ok _ m) (subset g m)
  · intro p m q n z
    have l : ∀ t,p.has t → ¬q.has t := by
      intro t x y
      have f := either m n z x y
      rw [g.cover] at f;unfold Box.ind at f;grind
    have := separate (g.ok _ m) (g.ok _ n) l
    unfold Before at this;unfold split;omega
  intro t x
  apply draw;rw [g.cover];unfold Box.ind;rw [if_pos x];decide

theorem twinCell (h : Central P) (t : Cell) :
    ∃ a, Twin (P.a+P.b) (P.c+P.d) (P.e+P.f) a t := by
  have := t.low;have := t.high
  unfold Central at h
  refine ⟨⟨P.a+P.b-t.x-1,P.c+P.d-t.y-1,P.e+P.f-t.z-1,by omega,by omega⟩,?_⟩
  simp only [Twin];omega

theorem matchShapes (g : Part s k P ps) (a : 0<s) (k0 : 0<k)
    (h : Central P) (n : ps.length≤4) (b : Stripes P ps F)
    {i j : Nat} (pi : occupied P F i) (pj : occupied P F j) (ne : i≠j)
    (f : Fits (P.a+P.b) (P.c+P.d) (P.e+P.f) F i j) : False := by
  have M := webOf g
  obtain ⟨p,u,ip⟩ := chooseTile M pi
  obtain ⟨q,v,jq⟩ := chooseTile M pj
  have eq : opposite P p=q := by
    have ok : (opposite P p).ok := by
      have := g.ok p u
      simp only [Box.ok,opposite,turn,move] at *;omega
    have x := g.areas _ u;have y := g.areas _ v
    simp only [weight,Int.natCast_one,Int.mul_one] at x y
    have z := (Few.flip P p).sameArea
    have pos : (0:Int)<k := by omega
    have ar : 0<p.area := by
      have := Int.mul_pos a a
      apply Int.lt_of_mul_lt_mul_left (a:=(k:Int)) (by grind) (by omega)
    have e : p.area=q.area := Int.eq_of_mul_eq_mul_left (by omega) (x.trans y.symm)
    apply included ok (g.ok _ v) _ (by omega) (by omega)
    intro t t0
    obtain ⟨r,m,l⟩ := M.cover _ (contain h (subset g u) t t0)
    obtain ⟨c,kc⟩ := twinCell h t
    have pc : p.has c := by
      simp only [opposite,turn,move,Box.has,Twin,Central] at kc t0 h ⊢;omega
    obtain ⟨c',cp,c1⟩ := ip
    have tj := f c t kc ((b.same p u c c' pc cp).trans c1)
    have e1 := (assign M n b).2 r m q v j ⟨t,l,tj⟩ jq
    rwa [←e1]
  exact noncongruent g u v (distinctTiles b ne u ip jq) (eq ▸ Few.flip P p)

theorem east (g : Part s k P ps) (a : 0<s) (k0 : 0<k)
    (h : Central P) (n : ps.length≤4) (r : Link P ps v w E) : False := by
  have b := hStripes (webOf g) r
  have sr : SumRule (P.a+P.b) (P.c+P.d) (P.e+P.f) := by unfold Central at h;unfold SumRule;omega
  rcases belt sr r.2.2.1 with f|f|f|f
  · exact matchShapes g a k0 h n b b.zero b.one (by decide) f
  · exact matchShapes g a k0 h n b b.one b.zero (by decide) f
  · exact matchShapes g a k0 h n b b.two b.three (by decide) f
  exact matchShapes g a k0 h n b b.three b.two (by decide) f
#print axioms east

end Quad05
