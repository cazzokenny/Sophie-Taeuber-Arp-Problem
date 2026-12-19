import Plus.FiveNear
namespace Five
set_option maxHeartbeats 1500000

def hom (a b : Int) : Co → Int
| [] => 0
| k::l => k*b^l.length+a*hom a b l

theorem clearDen (p : Co) {x : Rat} {a b : Int} (r : x*b=a) :
    (b:Rat)*hom a b p=(b:Rat)^p.length*val x p := by
  induction p with
  | nil => simp [val,hom]
  | cons k p ih =>
    rw [hom,val,List.length_cons,Rat.pow_succ]
    have w := congrArg (fun t : Rat => (b:Rat)*x*t) ih;dsimp only at w
    simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_pow,←r];grind

def Avoid (p : Co) (m : Nat) :=
  ∀ i j : Fin m, i.val≠0 ∨ j.val≠0 → hom (i.val:Int) j.val p % m ≠ 0

instance (p : Co) (m : Nat) : Decidable (Avoid p m) := by unfold Avoid;infer_instance

theorem residues (a b m : Int) (p : Co) :
    hom a b p%m=hom (a%m) (b%m) p%m := by
  have t (n : Nat) : b^n%m=(b%m)^n%m := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.pow_succ,Int.pow_succ,Int.mul_emod,Int.mul_emod ((b%m)^n),ih,Int.emod_emod]
  induction p with
  | nil => rfl
  | cons k p ih =>
    rw [hom,hom,Int.add_emod,Int.add_emod (k*(b%m)^p.length),Int.mul_emod,
      Int.mul_emod k ((b%m)^p.length),Int.mul_emod (a%m) (hom (a%m) (b%m) p),Int.mul_emod a (hom a b p),
      Int.emod_emod a,t,ih]

theorem reduced {m : Nat} (q : 1<m) (x : Rat) :
    x.num%(m:Int)≠0 ∨ (x.den:Int)%(m:Int)≠0 := by
  by_cases z : x.num%(m:Int)=0
  · right; intro r
    have d := Int.natAbs_dvd_natAbs.mpr (Int.dvd_of_emod_eq_zero z)
    have e := Int.natAbs_dvd_natAbs.mpr (Int.dvd_of_emod_eq_zero r)
    have h := Nat.dvd_gcd d e
    simp only [Int.natAbs_natCast] at h
    rw [Nat.coprime_iff_gcd_eq_one.mp x.reduced] at h
    have := Nat.eq_one_of_dvd_one h;omega
  exact .inl z

theorem noRoot {p : Co} {m : Nat} (q : 1<m) (h : Avoid p m) (x : Rat) : val x p≠0 := by
  have t : x*(↑(x.den:Int):Rat)=x.num := by
    have g := x.num_divInt_den
    rw [Rat.divInt_eq_div,Rat.intCast_natCast] at g
    rw [Rat.intCast_natCast]
    exact (congrArg (fun z : Rat => z * x.den) g).symm.trans
      (Rat.div_mul_cancel (by have := Rat.natCast_pos.mpr x.den_pos;grind))
  intro v
  have k := clearDen p t
  rw [v,Rat.intCast_natCast] at k
  have u := Rat.natCast_pos.mpr x.den_pos
  have c : hom x.num x.den p=0 := Rat.intCast_inj.mp (by rw [Rat.intCast_zero];grind)
  let a := x.num%(m:Int)
  let b := (x.den:Int)%(m:Int)
  have w : 0<(m:Int) := by omega
  have aa : 0≤a ∧ a<m := ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ w⟩
  have bb : 0≤b ∧ b<m := ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ w⟩
  have nd : a≠0 ∨ b≠0 := reduced q x
  have res := h ⟨a.toNat,by omega⟩ ⟨b.toNat,by omega⟩ (by dsimp;omega)
  dsimp only at res
  rw [Int.toNat_of_nonneg aa.1,Int.toNat_of_nonneg bb.1] at res
  apply res
  change hom (x.num%(m:Int)) ((x.den:Int)%(m:Int)) p%m=0
  rw [←residues,c];simp
end Five
