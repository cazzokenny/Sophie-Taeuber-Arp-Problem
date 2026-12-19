import Plus.CrownScaling
open Std Lean.Grind
namespace Exchange37
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {I : Type}
def spans (x : I → Vec) := ∀ r : Vec, (∀i,r.dot (x i)=0) → null r

theorem spans.detect {x : I → Vec} (h : spans x) (r : Vec) (u : ¬null r) :
    ∃i,r.dot (x i)≠0 := by
  apply Classical.byContradiction
  intro e
  exact u (h r fun i => Classical.byContradiction (fun d => e ⟨i,d⟩))

theorem spans.select {x : I → Vec} (h : spans x) :
    ∃i j k,(x i).dot ((x j).cross (x k))≠0 := by
  obtain ⟨i,hi⟩ := h.detect ⟨1,0,0⟩ (by simp [null])
  have nz : (x i).x≠0 := by simp only [Vec.dot] at hi;grind
  obtain ⟨j,hj⟩ := h.detect ⟨-(x i).y,(x i).x,0⟩ (by unfold null;simp only;grind)
  have p : ¬null ((x i).cross (x j)) := by
    simp only [Vec.dot,Vec.cross,null] at hj ⊢;grind
  obtain ⟨k,hk⟩ := h.detect _ p
  refine ⟨i,j,k,?_⟩
  simp only [Vec.dot,Vec.cross] at hk ⊢;grind

def mix (u v w t : Vec) : Vec :=
  ⟨u.x*t.x+v.x*t.y+w.x*t.z,u.y*t.x+v.y*t.y+w.y*t.z,u.z*t.x+v.z*t.y+w.z*t.z⟩

def read3 (u v w r : Vec) : Vec := ⟨r.dot u,r.dot v,r.dot w⟩

theorem read_mix (u v w r t : Vec) :
    (read3 u v w r).dot t=r.dot (mix u v w t) := by
  simp only [Vec.dot,read3,mix];grind

theorem cramer (u v w y : Vec) (h : u.dot (v.cross w)≠0) :
    ∃t,mix u v w t=y := by
  let a := (u.dot (v.cross w))⁻¹
  let d := u.dot (v.cross w)
  have e : a*d=1 := Field.inv_mul_cancel h
  let z := Vec.mk (y.dot (v.cross w)) (u.dot (y.cross w)) (u.dot (v.cross y))
  have t : mix u v w z=y.scale d := by
    simp only [mix,z,d,Vec.dot,Vec.cross,Vec.scale,Vec.mk.injEq];grind
  refine ⟨z.scale a,?_⟩
  calc
    _ = (mix u v w z).scale a := by simp only [mix,Vec.scale,Vec.mk.injEq];grind
    _ = y := by
      rw [t]
      have sc (r : Rat) : a*(d*r)=r := by rw [←Semiring.mul_assoc,e];grind
      simp [Vec.scale,sc]
end Exchange37
