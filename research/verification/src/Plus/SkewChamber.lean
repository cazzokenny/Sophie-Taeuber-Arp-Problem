import Plus.SkewSlice
open Std Lean.Grind Orientation.Four
namespace Frames39.Model
open Minty Slice
set_option maxHeartbeats 1250000
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {m : Slice I K} {c : Vec I K} {A : K}

theorem chamber (M : Model m) (lub : completeOrder K)
    (f : Affine m) (b : Bilinear m) (o : ∀ x, Minty.linear (fun v => m.omega v x))
    (a : 0<A) (p : m.points c) (n : ∀ i,c i≠0) (g : m.bounded c) :
    ∃ x,m.reduced A x ∧ (∀ i,0<c i*x i) ∧
       ∀ y,m.reduced A y → (∀ i,0<c i*y i) → x=y := by
  apply existsOfVI f a p n (uniformBound f b g A)
  intro e h r
  have c0 : m.cut c e c := ⟨p,fun i => by
    have := OrderedRing.mul_lt_mul_of_pos_right r (OrderedRing.sq_pos (n i));grind⟩
  obtain ⟨B,k⟩ := g
  have u : ∀ x,m.cut c e x → ∀ i,-B≤x i ∧ x i≤B :=
    fun x hx => k x hx.1 (hx.positive h n)
  have j : decreasing (m.cut c e) (m.fieldAt A) :=
    fun _ _ hx hy => concaveStep hx.1 hy.1 a (sameSign hx hy h n)
  exact solve lub m.faces m.all ⟨c,c0⟩ (cutDefined M.asHalfspaces _ _)
    (fun x _ => linearFlux f o x A) (cutConvex f _ _) u j (continuousOnCut f b h n _)

theorem oneSupport (M : Model m) (lub : completeOrder K)
    (f : Affine m) (b : Bilinear m) (o : ∀ x, Minty.linear (fun v => m.omega v x))
    (a : 0<A) (norm : total m.faces (fun _ => A)=3)
    (p : m.points c) (n : ∀ i,c i≠0) (g : m.bounded c) :
    ∃ q,M.solves A q ∧ (∀ i,0<c i*M.W q i) ∧
       ∀ r,M.solves A r → (∀ i,0<c i*M.W r i) → q=r := by
  obtain ⟨x,d,h,e⟩ := M.chamber lub f b o a p n g
  obtain ⟨q,rfl,s⟩ := (M.widths norm).mp d
  refine ⟨q,s,h,?_⟩
  intro r l j
  have w := e _ ((M.widths norm).mpr ⟨r,rfl,l⟩) j
  have u : m.RealRoot A (M.W q) (M.Z q) := (M.equivalent norm).mpr ⟨_,rfl,rfl,s⟩
  have v : m.RealRoot A (M.W r) (M.Z r) := (M.equivalent norm).mpr ⟨_,rfl,rfl,l⟩
  exact M.liftUnique q r w (by rw [formula u,formula v,w])
#print axioms chamber
#print axioms oneSupport
end Frames39.Model
