import Plus.StepSelTags
open Poly Local05 Lean.Grind
namespace Sel05
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1300000


variable {K : Type} [Field K] [Domain K] {E : Curve K} {D : Pair K} {c : K}

theorem squareProd {x y z v : K} (l : x≠0) (m : y≠0) (n : z≠0)
    (e : v*v=x*y*z) : Same (x*y) z := by
  apply Same.triple n;rw [←e]
  exact Same.double (fun h => Domain.prod (Domain.prod l m) n (by grind))

theorem FinitePt.matchTags (v : FinitePt E) (h : Same (D.a*D.b) c) :
    cls D=cls v.tags ↔ Allows D.a v.X ∧ Allows D.b (v.X+E.A) ∧ Allows c (v.X+E.B) := by
  rw [eqClass]
  have g := v.chosen
  have k := Branch.units g E.smooth
  dsimp only [tags]
  cases r : v.mode <;> rw [r] at g k <;>
    dsimp only [Branch.a,Branch.b,Branch.valid] at g k ⊢
  · have a := unitNZ g.1
    have b := unitNZ g.2
    exact patchRegular h a b (fun w => squareProd a b w v.onCurve)
  · have t := patchLeft D.right h (unitNZ k.1.left) (unitNZ k.1.right)
    have e : Allows D.a 0 ↔ Allows D.a v.X := by rw [g]
    rw [e] at t;exact t
  have p : Same (D.b*D.a) c := by rw [show D.b*D.a=D.a*D.b by grind];exact h
  have t := patchLeft D.left p (unitNZ k.2.left) (unitNZ k.2.right)
  have e : Allows D.b 0 ↔ Allows D.b (v.X+E.A) := by rw [g]
  rw [e] at t
  grind

theorem productY {a b x y z : K} (n : c≠0) (g : Same (a*b) c) :
    ∃ Y : K,Y*Y=(a*(x*x))*(b*(y*y))*(c*(z*z)) := by
  obtain ⟨t,_,e⟩ := (g.finish n).rev
  exact ⟨t*x*y*z,by grind⟩

theorem affineIff (l : c≠0) (h : Same (D.a*D.b) c) :
    (∃ v : FinitePt E,cls D=cls v.tags) ↔
    ∃ x y z : K,D.a*(x*x)+E.A=D.b*(y*y) ∧ D.a*(x*x)+E.B=c*(z*z) := by
  constructor
  · rintro ⟨v,e⟩
    obtain ⟨u,r,t⟩ := (v.matchTags h).mp e
    obtain ⟨x,p⟩ := allowsIff.mp u
    obtain ⟨y,q⟩ := allowsIff.mp r
    obtain ⟨z,g⟩ := allowsIff.mp t
    exact ⟨x,y,z,by grind,by grind⟩
  rintro ⟨x,y,z,u,v⟩
  obtain ⟨Y,e⟩ := productY (x:=x) (y:=y) (z:=z) l h
  let w : FinitePt E := ⟨D.a*(x*x),Y,by unfold On;rw [u,v];exact e⟩
  exact ⟨w,(w.matchTags h).mpr ⟨allowsIff.mpr ⟨x,rfl⟩,allowsIff.mpr ⟨y,u.symm⟩,
    allowsIff.mpr ⟨z,v.symm⟩⟩⟩

theorem infIff (h : Same (D.a*D.b) c) :
    cls D=cls (trivialPair K) ↔ Same D.a 1 ∧ Same D.b 1 ∧ Same c 1 := by
  rw [eqClass];change Same D.a 1 ∧ Same D.b 1 ↔ _
  constructor
  · rintro ⟨a,b⟩
    have t := h.rev.chain (a.mul b)
    rw [show (1:K)*1=1 by grind] at t
    exact ⟨a,b,t⟩
  exact fun v => ⟨v.1,v.2.1⟩
end Sel05
