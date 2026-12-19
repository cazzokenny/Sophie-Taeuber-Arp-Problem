import Plus.FiveMod
import Plus.StepLawUnits

namespace Prime98
open Five Poly
set_option maxHeartbeats 2400000
variable {p : Nat} {a b : Int} {l : Co}

/-- Only the p finite directions and the vertical direction are needed. -/
def test (p : Nat) (l : Co) :=
  decide (1<p) &&
  (List.range p).all (fun j => decide (1<j → p%j≠0)) &&
  decide (hom 1 0 l%(p:Int)≠0) &&
  (List.range p).all fun j => decide (hom j 1 l%(p:Int)≠0)

theorem scaled (a b t : Int) (l : Co) : hom (a*t) (b*t) l=t^(l.length-1)*hom a b l := by
  induction l with
  | nil => simp [hom]
  | cons c l ih =>
    cases l with
    | nil => simp [hom]
    | cons e l =>
      conv => rhs; arg 2; rw [hom]
      rw [hom,ih,Int.mul_pow]
      simp only [List.length_cons,Nat.add_one_sub_one,Int.pow_succ]
      grind

theorem unit (pr : IsPrime p) (h : a%(p:Int)≠0) :
    ∃t,a*t%(p:Int)=1 := by
  obtain ⟨t,k⟩ := Local05.invMod pr (a:=a) (fun v => h (Int.emod_eq_zero_of_dvd v))
  refine ⟨t,?_⟩
  have g : 1<(p:Int) := by have := pr.1;omega
  rw [show a*t=a*t-1+1 by omega,Int.add_emod,Int.emod_eq_zero_of_dvd k,Int.zero_add,
    Int.emod_emod,Int.emod_eq_of_lt (by omega) g]

theorem vanish (q : hom a b l%(p:Int)=0) (t : Int) :
    hom (a*t%(p:Int)) (b*t%(p:Int)) l%(p:Int)=0 := by
  rw [←residues,scaled,Int.mul_emod,q,Int.mul_zero,Int.zero_emod]

theorem projective (h : test p l=true) : IsPrime p ∧ Avoid l p := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨⟨lo,d⟩,inf⟩,aff⟩ := h
  have pr : IsPrime p := ⟨lo,fun j a b => d j b a⟩
  refine ⟨pr,?_⟩
  intro i j nz e
  have ii := i.isLt
  have jj := j.isLt
  by_cases z : j.val=0
  · obtain ⟨t,w⟩ := unit pr (a:=i.val)
      (by rw [Int.emod_eq_of_lt (by omega) (by omega)];omega)
    have v := vanish e t
    rw [w,z,Int.natCast_zero,Int.zero_mul,Int.zero_emod] at v
    exact inf v
  obtain ⟨t,w⟩ := unit pr (a:=j.val)
    (by rw [Int.emod_eq_of_lt (by omega) (by omega)];omega)
  have v := vanish e t
  rw [w] at v
  have f := Int.emod_nonneg ((i.val:Int)*t) (by omega : (p:Int)≠0)
  have g := Int.emod_lt_of_pos ((i.val:Int)*t) (by omega : (0:Int)<p)
  have u := aff ((i.val:Int)*t%p).toNat (by omega)
  rw [Int.toNat_of_nonneg f] at u
  exact u v

theorem impossible (h : test p l=true) (x : Rat) : Five.val x l≠0 :=
  noRoot (projective h).1.1 (projective h).2 x
#print axioms impossible
end Prime98
