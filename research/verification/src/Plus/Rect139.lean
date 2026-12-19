import Plus.RectStrip
open Poly Peel Contact
namespace Rect
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
variable {x y u v : Rat} {M k : Nat}

theorem build (k : Nat) (hx : 0<x) (xx : x≤1) (hy : 0<y) (yy : y≤1)
    (a : (M:Rat)*x*y=↑(3+k:Nat)) : ∃ u v ts, Filled M x y k u v ts := by
  induction k generalizing x y with
  | zero =>
    refine ⟨x,y,[],rfl,⟨hx,by grind⟩,⟨hy,by grind⟩,?_,?_,?_,?_,?_,?_⟩
    · simpa using a
    · intro e he;simp at he
    · intro e he;simp at he
    · intro f g;rw [cons,nil];grind
    · rfl
    · rfl
  | succ k ih =>
    rw [show 3+(k+1)=4+k by omega] at a
    obtain ⟨z,zn,zl,c,d⟩ := cut hx a
    obtain ⟨v,u,ts,h⟩ := ih hy yy zn (by grind) d
    exact ⟨u,v,_,insert h xx hy yy zl zn a c d⟩

abbrev F := (pieces 136).1
abbrev G := (pieces 136).2
theorem arithmetic :
    0<F.2 ∧ Nat.Coprime 2 F.2 ∧ (2:Nat)^134 ∣ F.1 ∧ ¬(2:Nat)^135∣F.1 ∧
    F.1<F.2 ∧ G.1<G.2 := by decide +kernel

theorem exact134 (h : ratio F 1 u) : exactLevel u 134 := by
  obtain ⟨d,cp,r,b,_,_⟩ := arithmetic
  have a : u*F.2=F.1 := by unfold ratio at h;rw [h];grind
  constructor
  · obtain ⟨t,z⟩ := r
    have nz := Rat.natCast_pos.mpr (show 0<(2:Nat)^134 by decide)
    refine ⟨F.2,d,cp,t,?_⟩
    rw [Rat.intCast_natCast]
    calc
      _ = (u*F.2)*(↑((2:Nat)^134):Rat)⁻¹ := by grind
      _ = (t:Rat)*(↑((2:Nat)^134)*(↑((2:Nat)^134):Rat)⁻¹) := by rw [a,z,Rat.natCast_mul];grind
      _ = _ := by rw [Rat.mul_inv_cancel _ (by grind)];grind
  · intro h1
    apply b;apply payPower twoPrime
    apply O.change (O.mul (O.natural _ F.2) h1)
    rw [←a];grind

theorem shorter {f : Nat × Nat} (h : ratio f 1 u) (b : f.1<f.2) : u<1 := by
  have t := Rat.natCast_lt_natCast.mpr b
  have r := Rat.natCast_pos.mpr (show 0<f.2 by omega)
  unfold ratio at h
  by_cases w : u<1
  · exact w
  have := Rat.mul_le_mul_of_nonneg_right (show 1≤u by grind) (show 0≤(f.2:Rat) by grind);grind

theorem sharp139 :
    ∃ u v ts, Notch 139 3 u v ts ∧ exactLevel u 134 ∧ ratio F 1 u ∧ ratio G 1 v := by
  obtain ⟨u,v,ts,a⟩ := build (M:=139) (x:=1) (y:=1) 136 (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)
  obtain ⟨_,_,_,_,f,g⟩ := arithmetic
  refine ⟨u,v,ts,?_,exact134 a.uvalue,a.uvalue,a.vvalue⟩
  refine ⟨by decide,by decide,by rw [a.length],⟨a.xside.1,shorter a.uvalue f⟩,
    ⟨a.yside.1,shorter a.vvalue g⟩,?_,a.correct,a.weightOne,?_⟩
  · exact a.area
  · intro x y
    unfold mass;rw [a.split];simp only [weight,corner];grind

theorem theoremB :
    (∀ (N : Nat) (u v : Rat) (ts : List Box), Notch N 3 u v ts → level u 134 → 139≤N) ∧
    ∃ u v ts, Notch 139 3 u v ts ∧ exactLevel u 134 ∧ ratio F 1 u ∧ ratio G 1 v :=
  ⟨fun _ _ _ _ h hu => bound139 h hu,sharp139⟩
#print axioms theoremB
end Rect
