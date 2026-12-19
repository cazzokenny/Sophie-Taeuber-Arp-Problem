import Plus.RectTable
open Contact Poly Peel
namespace Rect.Census
set_option maxHeartbeats 1000000
variable {u v b x : Rat} {t : Nat} {ts : List Box}
theorem reverse {n : Nat} (nz : u≠0) (e : exactLevel u n) :
    small 2 (power n) u := by
  by_cases k : small 2 (power n) u
  · exact k
  have z := strictRatio twoPrime k nz (pnz _)
  apply False.elim;apply e.2;apply z.change
  rw [Rat.div_def,Rat.natCast_ofNat,Nat.pow_succ,Rat.natCast_mul,Rat.natCast_ofNat,
    invert (natnz (Nat.pow_pos (n:=n) (by decide : 0<2))) (by decide : (2:Rat)≠0)]
  unfold power;grind

theorem axes (h : Notch 139 3 u v ts) (e : exactLevel u 134) :
    Level u 1 134 ∧ Level 1 v 134 := by
  have un : u≠0 := by have := h.first;grind
  have vn : v≠0 := by have := h.second;grind
  have a : small 2 u (power 134) := e.1
  have w := reverse un e
  have r : (139:Rat)*u*v=3 := by simpa using h.ratio
  have q : O 2 (139:Rat)⁻¹ := by
    have l := invNat (p:=2) (i:=139) (by decide) (by decide)
    simpa using l
  have l : O 2 (3:Rat)⁻¹ := by
    have i := invNat (p:=2) (i:=3) (by decide) (by decide)
    simpa using i
  have o : small 2 (v*u) 1 := by
    have z : O 2 3 := by simpa using O.natural 2 3
    have d : O 2 (v*u) := by
      apply (z.mul q).change
      rw [←r,show (139:Rat)*u*v*139⁻¹=v*u*(139*139⁻¹) by grind,
        Rat.mul_inv_cancel _ (by decide)];grind
    exact O.mul d ((one _).change (by decide +kernel))
  have i : small 2 1 (v*u) := by
    have z : O 2 139 := by simpa using O.natural 2 139
    apply (z.mul l).change
    rw [Rat.one_mul]
    have i : (v*u)*(139*3⁻¹)=1 := by
      rw [show v*u*(139*3⁻¹)=139*u*v*3⁻¹ by grind,r,Rat.mul_inv_cancel _ (by decide)]
    calc
      _ = (139*3⁻¹)*((v*u)*(v*u)⁻¹) := by rw [Rat.mul_inv_cancel _ (nonzero vn un)];grind
      _ = ((v*u)*(139*3⁻¹))*(v*u)⁻¹ := by grind
      _ = _ := by rw [i];grind
  refine ⟨⟨un,by decide,by rw [Rat.one_mul];exact a,by rw [Rat.one_mul];exact w⟩,
    ⟨by decide,vn,?_,?_⟩⟩
  · exact i.trans ((small.refl _ vn).times a vn (pnz _)) (nonzero vn un)
  · exact ((small.refl _ vn).times w vn un).trans o (nonzero vn un)

theorem compare {s t : Rat} {q : Nat} (u : small q s t) (v : small q t s)
    (a : s≠0) (b : t≠0) (ts : List Box) : count q 0 s ts=count q 0 t ts :=
  Nat.le_antisymm (mono _ _ u a) (mono _ _ v b)

theorem paired (h : Notch 139 3 u v ts) (e : exactLevel u 134)
    (a : 1≤t) (b : t≤134) :
    count 2 0 (power t) ts=mark t-3 ∧
    count 2 0 (v*power (135-t)) (ts.map Box.flip)=139-mark t ∧ 4≤mark t ∧ mark t≤138 := by
  obtain ⟨l,r⟩ := axes h e
  have z := h.size
  have len : ts.length=136 := by omega
  have d : (ts.map Box.flip).length=136 := by rw [List.length_map,len]
  have x := of_decide_eq_true (List.all_eq_true.mp table.2.2.2 (t-1) (by simp;omega))
  rw [show t-1+1=t by omega,show 134-(t-1)=135-t by omega] at x
  obtain ⟨low,high,k,j⟩ := x
  refine ⟨?_,?_,low,high⟩
  · rw [←Rat.one_mul (power t)]
    apply chosen (f:=ascending) l (upRule twoPrime h) b a
    · rw [len];exact table.2.1
    · rw [len];exact k
  · apply chosen (f:=descending) r (downRule twoPrime h.flip) (by omega) (by omega)
    · rw [d];exact table.2.2.1
    · rw [d];exact j
#print axioms paired
end Rect.Census
