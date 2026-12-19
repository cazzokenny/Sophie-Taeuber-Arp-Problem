import Plus.SkewTests
open Std Lean.Grind
namespace Frames39.Slice
set_option maxHeartbeats 1100000
variable {K I : Type} [CommRing K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
variable {m : Slice I K} {x y z b h t : I → K} {A : K}

theorem nonzeroProduct {a b : K} (p : a≠0) (q : a*b=0) : b=0 := by
  by_cases r : b=0
  · exact r
  have := OrderedRing.mul_lt_mul_of_pos_left (OrderedRing.sq_pos p) (OrderedRing.sq_pos r)
  rw [show b^2*a^2=(a*b)^2 by grind,q] at this;grind

theorem clearLast (w : ∀ i,x i≠0) (f : ∀ i,h i=0)
    (q : ∀ i,polar (m.atRow x z i) (m.atRow h t i)=0) : ∀ i,t i=0 := by
  intro i;apply nonzeroProduct (w i)
  obtain ⟨l,r⟩ := m.zeroR h f i
  have p := q i;dsimp only [polar,atRow] at p;rw [f i,l,r] at p;grind

theorem reality (a : 0<A) (p : m.ComplexRoot A x z h t) :
    (∀ i,h i=0) ∧ (∀ i,t i=0) ∧ m.RealRoot A x z := by
  have g := cancel m.faces (m.atRow x z) (m.atRow h t) 1
    (by intro i _;have := p.realArea i;grind) (fun i _ => p.imagArea i)
    (by
      intro i _;dsimp only [atRow]
      have u := OrderedRing.sq_nonneg (a:=x i)
      have v := OrderedRing.sq_nonneg (a:=h i)
      rcases p.finite i with c|c <;> have := OrderedRing.sq_pos c <;> grind)
    (p.imagTest.zero p.imaginary)
  have f : ∀ i,h i=0 := fun i => g i (m.all i)
  have w : ∀ i,x i≠0 := fun i => (p.finite i).resolve_right (fun u => u (f i))
  refine ⟨f,clearLast w f p.imagArea,p.normalized,w,?_,p.realTest⟩
  intro i
  have r := p.realArea i
  have zero : diag (m.atRow h t i)=0 := by
    obtain ⟨j,k⟩ := m.zeroR h f i
    dsimp only [atRow,diag];rw [f i,j,k];grind
  rw [zero] at r;grind

theorem nonsingular (a : 0<A) (p : m.RealRoot A x z) (d : m.Linearized x z h t) :
    (∀ i,h i=0) ∧ (∀ i,t i=0) := by
  have g := cancel m.faces (m.atRow x z) (m.atRow h t) 0
    (by intro i _;rw [p.area];grind) (fun i _ => d.2.2 i)
    (by intro i _;dsimp only [atRow];have := OrderedRing.sq_pos (p.finite i);grind)
    (d.2.1.zero d.1)
  have f : ∀ i,h i=0 := fun i => g i (m.all i)
  exact ⟨f,clearLast p.finite f d.2.2⟩

theorem unique (a : 0<A) (p : m.RealRoot A x z) (q : m.RealRoot A y b)
    (same : ∀ i,0<x i*y i) : x=y ∧ z=b := by
  have g := cancel m.faces (fun i => add (m.atRow x z i) (m.atRow y b i))
    (m.atRow (diff x y) (diff z b)) (-1)
    (by
      intro i _
      rw [atDiff]
      have l := p.area i;have r := q.area i
      dsimp only [diag,add,sub] at l r ⊢;grind)
    (by
      intro i _
      rw [atDiff]
      have l := p.area i;have r := q.area i
      dsimp only [diag,polar,add,sub] at l r ⊢;grind)
    (by intro i _;dsimp only [atRow,add,diff];have := same i;grind)
    ((p.eqns.difference q.eqns).zero (m.parallel _ _ p.normalized q.normalized))
  have f : x=y := by
    funext i
    have k := g i (m.all i);dsimp only [atRow,diff] at k;grind
  subst y;refine ⟨rfl,?_⟩
  funext i
  have v : x i*(z i-b i)=0 := by
    have l := p.area i;have r := q.area i
    dsimp only [diag,atRow] at l r;grind
  have := nonzeroProduct (p.finite i) v;grind
#print axioms reality
#print axioms nonsingular
#print axioms unique
end Frames39.Slice
