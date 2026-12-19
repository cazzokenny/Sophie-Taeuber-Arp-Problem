import Plus.More67Residue
namespace More67
open Narrow Count15
set_option maxHeartbeats 900000
variable {a b i j u v s t c d e f : Nat}

theorem Parts.check (R : Parts u v s t c d e f) :
    c*d∈products ∧ badEven c d e f=true := by
  have g := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp table_ok _ R.c₀) _ R.d₀) _ R.e₀) _ R.f₀
  simpa only [prodPass R.prod,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    List.contains_iff_mem] using g

theorem Quad.odd (Q : Quad a b i j u v s t) (pb : 0<b) (unit : ¬prime∣a) (ob : ¬2∣b) :
    ¬2∣a := by
  rintro ⟨k,rfl⟩
  obtain ⟨c,d,e,f,R⟩ := Q.parts pb unit
  have w : 32∣s*t := by
    have eq : prime*b^2*(s*t) = 32*(3*k^2*u*v) := by
      rw [←Nat.mul_assoc,←Q.eq];grind
    have co : Nat.Coprime 2 b := Junction.cop (by
      refine ⟨by decide,?_⟩;intro x y z;omega) ob
    have h : Nat.Coprime 32 b := co.pow_left 5
    exact ((show Nat.Coprime 32 prime by decide).mul_right (h.pow_right 2)).dvd_of_dvd_mul_left ⟨_,eq⟩
  have short {x : Nat} (h : 1≤x) (g : x≤2) : x∈branches := by simp [branches];omega
  have r := List.all_eq_true.mp (List.all_eq_true.mp R.check.2 _
    (short Q.i₀ Q.i₂)) _ (short Q.j₀ Q.j₂)
  rw [localTrue (m:=3) (p:=3) (by unfold Valid;decide) (by decide) (by decide) Q R w,
    localTrue (m:=32) (p:=2) (by unfold Valid;decide +kernel) (by decide) (by decide) Q R w] at r
  contradiction

theorem evenBase (pa : 0<a) (pb : 0<b) (unit : ¬prime∣a) (ea : 2∣a) (ob : ¬2∣b)
    (il : 1≤i) (ih : i≤2) (jl : 1≤j) (jh : j≤2) :
    ¬Root (Beq (24*(a:Int)^2) (prime*(b:Int)^2) i j) := by
  intro r
  obtain ⟨u,v,s,t,Q⟩ := boxBase pa pb il ih jl jh r
  exact Q.odd pb unit ob ea
end More67
