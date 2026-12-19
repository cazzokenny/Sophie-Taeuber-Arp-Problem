import Plus.FiveNear
namespace Five
set_option maxHeartbeats 2000000
def plus : Co → Co → Co
| [],q => q
| a::p,[] => a::p
| a::p,b::q => (a+b)::plus p q
def times (a : Int) (p : Co) := p.map (fun z => a*z)
def diff (p q : Co) := plus p (times (-1) q)
def prod : Co → Co → Co
| [],_ => []
| a::p,q => plus (times a q) (0::prod p q)

theorem vp (x : Rat) (p q : Co) : val x (plus p q)=val x p+val x q := by
  induction p generalizing q with
  | nil => simp [val,plus]<;>grind
  | cons a p ih =>
    cases q with
    | nil => simp [val,plus]<;>grind
    | cons b q => simp only [plus,val,ih,Rat.intCast_add];grind
theorem vt (x : Rat) (a : Int) (p : Co) : val x (times a p)=a*val x p := by
  unfold times
  induction p with
  | nil => simp [val]
  | cons b p ih => simp only [List.map_cons,val,ih,Rat.intCast_mul];grind
theorem vd (x : Rat) (p q : Co) : val x (diff p q)=val x p-val x q := by
  simp only [diff,vp,vt,Rat.intCast_neg,Rat.intCast_ofNat];grind
theorem vm (x : Rat) (p q : Co) : val x (prod p q)=val x p*val x q := by
  induction p with
  | nil => simp [prod,val]
  | cons b p ih => simp only [prod,vp,vt,val,ih,Rat.intCast_zero];grind
theorem vs (x : Rat) (i : Int) : val x [i]=i := by simp [val];grind
theorem vz (x : Rat) : val x []=0 := rfl
def same (p q : Co) := (diff p q).all (· == 0)
theorem sameVal {p q : Co} (h : same p q=true) (x : Rat) : val x p=val x q := by
  have z : ∀ r : Co, r.all (· == 0)=true → val x r=0 := by
    intro r
    induction r with
    | nil => intro _;rfl
    | cons a l ih =>
      simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq]
      rintro ⟨rfl,b⟩;simp [val,ih b];grind
  have := z _ h
  rw [vd] at this;grind
def mass : Co → Int
| [] => 0
| a::l => max a (-a)+mass l
def good : Co → Bool
| [] => true
| a::l => decide (mass l≤a)
theorem massBound (l : Co) (x : Rat) (u : UnitI x) :
    -(mass l:Rat)≤val x l ∧ val x l≤mass l := by
  induction l with
  | nil => simp [mass,val];decide
  | cons a l ih =>
    have y := Rat.intCast_le_intCast.mpr (show a≤max a (-a) by omega)
    have z := Rat.intCast_le_intCast.mpr (show -a≤max a (-a) by omega)
    rw [Rat.intCast_neg] at z
    have := Rat.mul_le_mul_of_nonneg_left ih.1 u.1
    have := Rat.mul_le_mul_of_nonneg_left ih.2 u.1
    have := Rat.mul_le_mul_of_nonneg_right u.2 (show 0≤(mass l:Rat) by grind)
    simp only [val,mass,Rat.intCast_add];grind
theorem goodVal {l : Co} (h : good l=true) (x : Rat) (u : UnitI x) : 0≤val x l := by
  cases l with
  | nil => exact Rat.le_refl
  | cons a l =>
    have y := Rat.intCast_le_intCast.mpr (show mass l≤a from of_decide_eq_true h)
    have z := massBound l x u
    have := Rat.mul_le_mul_of_nonneg_left z.1 u.1
    have := Rat.mul_le_mul_of_nonneg_right u.2 (show 0≤(mass l:Rat) by grind)
    simp only [val];grind
end Five
