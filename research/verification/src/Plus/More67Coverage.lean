import Plus.More67Visit
import Plus.More67Count
namespace More67
open Narrow Poly
set_option maxHeartbeats 1400000
set_option maxRecDepth 5200
variable {k a b v w q B d i n : Nat} {fs gs : Factors} {ds : List Nat}

def tiny : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37]

def approvedFactors (fs : Factors) : Bool :=
  fs.all fun y => tiny.contains y.1 || midPrime y.1

theorem certifiedPrime (h : (tiny.contains q || midPrime q) = true) : IsPrime q := by
  rw [Bool.or_eq_true] at h
  rcases h with f|f
  · have z : ∀x∈tiny,1<x ∧ ∀d∈List.range x,1<d → x%d≠0 := by decide +kernel
    obtain ⟨u,h⟩ := z _ (List.contains_iff_mem.mp f)
    exact ⟨u,fun d g p => h d (List.mem_range.mpr p) g⟩
  exact midPrime_ok f

theorem powerPiece (p : IsPrime q) (h : v∣q^i) : ∃j,j≤i ∧ v=q^j := by
  induction i generalizing v with
  | zero =>
    rw [Nat.pow_zero] at h
    exact ⟨0,Nat.le_refl _,Nat.eq_one_of_dvd_one h⟩
  | succ i ih =>
    rw [Nat.pow_succ] at h
    obtain ⟨x,y,f,g,rfl⟩ := Nat.dvd_mul.mp h
    obtain ⟨j,l,rfl⟩ := ih f
    have x₁ := Nat.le_of_dvd (show 0<q by have := p.1;omega) g
    have y₁ := Nat.pos_of_dvd_of_pos g (by have := p.1;omega)
    by_cases t : y=q
    · exact ⟨j+1,by omega,by rw [t,Nat.pow_succ]⟩
    by_cases u : 1<y
    · exact False.elim (p.2 y u (by omega) (Nat.mod_eq_zero_of_dvd g))
    exact ⟨j,by omega,by rw [show y=1 by omega,Nat.mul_one]⟩

theorem visited (h : approvedFactors fs=true) (dv : v∣total fs)
    (pv : 0<v) (cap : (d*v)^3≤B) : d*v∈visits B fs d := by
  have e : Nat.ble (d^3) B=true := Nat.ble_eq.mpr (Nat.le_trans (Nat.pow_le_pow_left
    (by simpa using Nat.mul_le_mul_left d pv : d≤d*v) 3) cap)
  induction fs generalizing d v with
  | nil =>
    rw [visits,e,if_pos rfl,show v=1 from Nat.eq_one_of_dvd_one dv,Nat.mul_one]
    exact List.mem_singleton.mpr rfl
  | cons y fs ih =>
    obtain ⟨q,i⟩ := y
    rw [total] at dv
    obtain ⟨x,z,g,m,rfl⟩ := Nat.dvd_mul.mp dv
    simp only [approvedFactors,List.all_cons,Bool.and_eq_true] at h
    obtain ⟨j,l,rfl⟩ := powerPiece (certifiedPrime h.1) g
    rw [visits,e,if_pos rfl,←Nat.mul_assoc]
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    have zp : 0<z := Nat.pos_of_mul_pos_left pv
    rw [←Nat.mul_assoc] at cap
    apply ih h.2 m zp cap
    exact Nat.ble_eq.mpr (Nat.le_trans (Nat.pow_le_pow_left
      (by simpa using Nat.mul_le_mul_left (d*q^j) zp : d*q^j≤d*q^j*z) 3) cap)

def Necessary (k a b : Nat) :=
  ∃v,0<v ∧ v∣24*b ∧ v^3≤bound k b ∧ ¬ClearAt k a b v

def completeData (k b : Nat) (fs gs : Factors) (ds : List Nat) : Bool :=
  approvedFactors fs && approvedFactors gs && (total fs*total gs==24*b) &&
  (visits (bound k b) fs 1==ds)

theorem notNecessary (h : completeData k b fs gs ds=true) (g : ClearList k a b gs ds) :
    ¬Necessary k a b := by
  simp only [completeData,Bool.and_eq_true,beq_iff_eq] at h
  rintro ⟨v,p,d,m,n⟩
  rw [←h.1.2] at d
  obtain ⟨x,y,r,w,rfl⟩ := Nat.dvd_mul.mp d
  have px : 0<x := Nat.pos_of_mul_pos_right p
  have py : 0<y := Nat.pos_of_mul_pos_left p
  have s : x∈ds := by
    rw [←h.2]
    have l : x^3≤bound k b := Nat.le_trans (Nat.pow_le_pow_left
      (by simpa using Nat.mul_le_mul_left x py : x≤x*y) 3) m
    simpa using visited (d:=1) h.1.1.1 r px (by simpa using l)
  exact n (g _ s _ (visited h.1.1.2 w py m))
end More67
