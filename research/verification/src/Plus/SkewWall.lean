import Plus.SkewFormula
import Plus.ConeInterval
open Std Lean.Grind Orientation.Four
namespace Frames39.Slice
set_option maxHeartbeats 1450000
variable {K I : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def cut (m : Slice I K) (c : I → K) (e : K) (x : I → K) :=
  m.points x ∧ ∀ i,e*(c i)^2≤c i*x i
def flux (m : Slice I K) (A : K) (v x : I → K) :=
  total m.faces (m.form v x (m.B A x))-m.omega v x
def boundTerm (m : Slice I K) (A : K) (c x : I → K) :=
  total m.faces (fun i => A+m.R c i*m.R x i+m.S c i*m.S x i)+m.omega (diff c x) x

variable {m : Slice I K} {A e : K} {x c : I → K}
theorem cut.positive (k : m.cut c e x) (p : 0<e) (n : ∀ i,c i≠0) (i : I) :
    0<c i*x i := by
  have := OrderedRing.mul_lt_mul_of_pos_left (OrderedRing.sq_pos (n i)) p
  have := k.2 i;grind
theorem cut.nonzero (k : m.cut c e x) (p : 0<e) (n : ∀ i,c i≠0) (i : I) : x i≠0 := by
  have f := k.positive p n i;intro u;rw [u] at f;grind

theorem radial (m : Slice I K) (A : K) (c x : I → K) (nz : ∀ i,x i≠0) :
    m.flux A (diff c x) x=pairing m.faces c (m.B A x)-m.boundTerm A c x := by
  have g : m.form (diff c x) x (m.B A x)=
      fun i => c i*m.B A x i-(A+m.R c i*m.R x i+m.S c i*m.S x i) := by
    funext i
    have z := m.evalB A nz i
    dsimp only [diag,atRow] at z
    unfold form;rw [m.rowR,m.rowS];dsimp only [diff];grind
  unfold flux pairing boundTerm
  rw [g,sumDiff];grind

theorem termBound (a : 0<A) (p : 0<e) (n : ∀ i,c i≠0) (k : m.cut c e x) (i : I) :
    A≤x i*m.B A x i ∧ 0≤c i*m.B A x i := by
  have g := m.evalB A (k.nonzero p n) i
  dsimp only [diag,atRow] at g
  have u := OrderedRing.sq_nonneg (a:=m.R x i)
  have v := OrderedRing.sq_nonneg (a:=m.S x i)
  have r : A≤x i*m.B A x i := by grind
  refine ⟨r,?_⟩
  have t := OrderedRing.mul_lt_mul_of_pos_left (show 0<x i*m.B A x i by grind) (k.positive p n i)
  by_cases z : 0≤c i*m.B A x i
  · exact z
  have := OrderedRing.mul_lt_mul_of_pos_right (show c i*m.B A x i<0 by grind)
    (OrderedRing.sq_pos (k.nonzero p n i))
  grind

theorem each (L : List I) (f : I → K) (b : ∀ i,0≤f i) :
    0≤total L f ∧ ∀ i∈L, f i≤total L f := by
  induction L with
  | nil => simp [total];grind
  | cons i l ih =>
    rw [show total (i::l) f=f i+total l f by simp [total],List.forall_mem_cons]
    have := ih.1;have := b i
    exact ⟨by grind,by grind,fun j hj => by have := ih.2 _ hj;grind⟩

theorem interior {T : K} (a : 0<A) (p : 0<e) (n : ∀ i,c i≠0)
    (k : m.cut c e x) (q : e*T<A) (l : m.boundTerm A c x≤T)
    (u : m.flux A (diff c x) x≤0) : ∀ i,e*(c i)^2<c i*x i := by
  rw [radial m A c x (k.nonzero p n)] at u
  intro i
  have r := (each m.faces (fun j => c j*m.B A x j)
    (fun j => (termBound a p n k j).2)).2 i (m.all i)
  change c i*m.B A x i≤pairing m.faces c (m.B A x) at r
  have b := OrderedRing.mul_le_mul_of_nonneg_left
    (show c i*m.B A x i≤T by grind) (show 0≤e by grind)
  by_cases g : e*(c i)^2<c i*x i
  · exact g
  have f := k.2 i
  have z := nonzeroProduct (n i) (show c i*(x i-e*c i)=0 by grind)
  have h := (termBound a p n k i).1
  rw [show x i=e*c i by grind] at h
  grind
#print axioms interior
end Frames39.Slice
