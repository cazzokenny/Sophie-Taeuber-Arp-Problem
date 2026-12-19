import Plus.Gate66Packet

/-! A root of a homogeneous integer equation gives an affine root
modulo every modulus for which the leading coefficient is a unit. -/
open Ring65
namespace Gate66
set_option maxHeartbeats 1200000

variable {x y A : Int} {m : Nat} {l : List Int}

theorem primitive (p : 0<x) (q : 0<y) :
    ∃u v g : Int,x=g*u ∧ y=g*v ∧ 0<g ∧ v.natAbs.Coprime u.natAbs := by
  let d := y.natAbs.gcd x.natAbs
  have h : 0<d := Nat.gcd_pos_of_pos_left _ (by omega)
  refine ⟨(x.natAbs/d:Nat),(y.natAbs/d:Nat),d,?_,?_,by omega,?_⟩
  · rw [← Int.natCast_mul,Nat.mul_div_cancel' (show d ∣ x.natAbs from Nat.gcd_dvd_right _ _)]
    omega
  · rw [← Int.natCast_mul,Nat.mul_div_cancel' (show d ∣ y.natAbs from Nat.gcd_dvd_left _ _)]
    omega
  exact Nat.coprime_div_gcd_div_gcd h

def atN (a x : Nat) : List Nat → Nat
  | [] => a
  | j::r => x*atN a x r+j

def red (m : Nat) (x : Int) : Nat := (x%m).toNat

theorem redEq (pos : 0<m) (x : Int) : (red m x:Int)=x%m :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem modEq (pos : 0<m) (x : Nat) (A : Int) (l : List Int) :
    (atN (red m A) x (l.map (red m)):Int)%m=hom A x 1 l % m := by
  induction l with
  | nil => simp only [List.map,atN,redEq pos,hom,Int.emod_emod]
  | cons a l ih =>
    simp only [List.map,atN,hom,Int.one_pow,Int.mul_one,Int.natCast_add,Int.natCast_mul,redEq pos]
    rw [Int.add_emod,Int.mul_emod,ih,Int.emod_emod,← Int.mul_emod,← Int.add_emod]

def scan (m : Nat) (A : Int) (l : List Int) : Bool :=
  let v := l.map (red m)
  let t := red m A
  (List.range m).all (fun x => !(atN t x v % m == 0))

theorem scanDeny (pos : 0<m) (s : scan m A l = true)
    (h : 0≤x) (u : x<m) (e : (m:Int)∣hom A x 1 l) : False := by
  have t := List.all_eq_true.mp s x.toNat (List.mem_range.mpr (by omega))
  have f := modEq pos x.toNat A l
  rw [Int.toNat_of_nonneg h,Int.emod_eq_zero_of_dvd e,← Int.natCast_emod] at f
  have r : atN (red m A) x.toNat (l.map (red m)) % m=0 := by omega
  simp only [r,beq_self_eq_true,Bool.not_true] at t
  contradiction

def testMod (m inv : Nat) (A : Int) (l : List Int) : Bool :=
  Nat.blt 1 m && (red m (A*(inv:Int)) == 1) && scan m A l

theorem noMod {inv : Nat} (p : 0<x) (q : 0<y)
    (h : testMod m inv A l = true) : hom A x y l≠0 := by
  simp only [testMod,Bool.and_eq_true,Nat.blt_eq,beq_iff_eq] at h
  obtain ⟨⟨j,o⟩,s⟩ := h
  have pos : 0<m := by omega
  have r : UnitAt m A := by
    have w := redEq pos (A*(inv:Int))
    rw [o,Int.emod_def] at w
    exact ⟨inv,A*inv/m,by omega⟩
  obtain ⟨a,b,g,rfl,rfl,v,t⟩ := primitive p q
  intro e
  rw [homScale] at e
  have nz : g^l.length≠0 := by
    have aux (d : Nat) : g^d≠0 := by
      induction d with
      | zero => simp
      | succ d ih => rw [Int.pow_succ];exact Int.mul_ne_zero ih (by omega)
    exact aux _
  have f := (Int.mul_eq_zero.mp e).resolve_left nz
  have z := r.factor (denDivide t (show b∣hom A a b l by rw [f];exact Int.dvd_zero _))
  obtain ⟨w,lo,hi,d⟩ := residue z (by omega) a
  exact scanDeny pos s lo hi (initialRoot z f d)
#print axioms noMod
end Gate66
