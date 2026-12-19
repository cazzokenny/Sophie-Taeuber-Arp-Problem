import Plus.Interleave
open Poly Poly.Lengths Peel
namespace Exact
set_option maxHeartbeats 1300000
def Hot (k : Nat) (x : Rat) := ∃ a b : Int, b%2=1 ∧ x*b=(2:Rat)^k*a
def Cold (k : Nat) (x : Rat) := ∃ y, Hot k y ∧ x*y=1
variable {k l : Nat} {x y : Rat}

theorem powSum (a b : Nat) : (2:Rat)^(a+b)=(2:Rat)^a*2^b := by
  induction b with
  | zero => simp
  | succ b ih => rw [←Nat.add_assoc,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]

theorem Hot.shrink (h : Hot k x) (u : l≤k) : Hot l x := by
  obtain ⟨a,b,o,e⟩ := h
  refine ⟨2^(k-l)*a,b,o,?_⟩
  rw [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat,←Rat.mul_assoc,←powSum,Nat.add_sub_of_le u,e]
theorem Cold.shrink (h : Cold k x) (u : l≤k) : Cold l x := by
  obtain ⟨a,b,c⟩ := h;exact ⟨a,b.shrink u,c⟩

theorem Hot.join (h : Hot k x) (g : Hot l y) : Hot (k+l) (x*y) := by
  obtain ⟨a,b,o,e⟩ := h
  obtain ⟨u,v,w,r⟩ := g
  refine ⟨a*u,b*v,oddmul _ _ o w,?_⟩
  rw [Rat.intCast_mul,Rat.intCast_mul,powSum,show x*y*(b*v)=x*b*(y*v) by grind,e,r];grind
theorem Hot.notOne (h : Hot 1 1) : False := by
  obtain ⟨a,b,o,e⟩ := h
  have t : b=2*a := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul,Rat.intCast_ofNat];simp at e;grind
  omega
theorem versus (h : Hot k x) (g : Cold l y) (z : 1≤k+l) : x≠y := by
  rintro rfl
  obtain ⟨a,b,e⟩ := g
  have t := (h.join b).shrink z
  rw [e] at t;exact t.notOne

theorem fromOdd (h : Odd x) : Hot 0 x ∧ Cold 0 x := by
  obtain ⟨a,b,oa,ob,e⟩ := h
  have u : (a:Rat)≠0 := by
    intro k;have v := Rat.intCast_inj.mp (show (a:Rat)=(↑(0:Int):Rat) by simpa using k);omega
  refine ⟨⟨a,b,ob,by simpa using e⟩,b/a,⟨b,a,oa,by rw [Rat.div_mul_cancel u];simp⟩,?_⟩
  rw [Rat.div_def,←Rat.mul_assoc,e,Rat.mul_inv_cancel _ u]

theorem hotFrac {a b : Int} (o : b%2=1) (e : x*b=a) : Hot 0 x :=
  ⟨a,b,o,by simpa using e⟩
theorem evenFrac {a b : Int} (o : b%2=1) (p : a%2=0) (e : x*b=a) : Hot 1 x := by
  refine ⟨a/2,b,o,?_⟩
  have v := congrArg (fun z : Int => (z:Rat)) (by omega : a=2*(a/2))
  simp only [Rat.intCast_mul,Rat.intCast_ofNat] at v
  rw [e];simp;exact v

theorem Hot.grow (h : Hot k x) (a b : Nat) (p : a%2=0) (o : b%2=1)
    (e : y*b=x*a) : Hot (k+1) y := by
  obtain ⟨u,v,w,r⟩ := h
  refine ⟨u*(↑(a/2:Nat)),v*b,oddmul _ _ w (by omega),?_⟩
  have t := congrArg (fun n : Nat => (n:Rat)) (by omega : a=2*(a/2))
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at t
  rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_natCast,
    Rat.mul_comm (v:Rat),←Rat.mul_assoc,e,Rat.mul_assoc,Rat.mul_comm (a:Rat),←Rat.mul_assoc,
    r,t,Rat.pow_succ];grind

theorem Cold.grow (h : Cold k x) (a b : Nat) (p : a%2=0) (o : b%2=1)
    (py : 0<y) (e : y*a=x*b) : Cold (k+1) y := by
  obtain ⟨v,hv,t⟩ := h
  have i := Rat.mul_inv_cancel y (by grind)
  refine ⟨y⁻¹,hv.grow a b p o ?_,i⟩
  apply canc py
  calc
    _ = (y*y⁻¹)*b := by grind
    _ = (x*v)*b := by rw [i,t]
    _ = v*(x*b) := by grind
    _ = _ := by rw [←e];grind

theorem productH {z} (h : Hot k x) (u : Cold l z) (e : x*y=z) :
    Cold (k+l) y := by
  obtain ⟨v,b,t⟩ := u
  exact ⟨x*v,h.join b,by rw [←e] at t;grind⟩
theorem productC {z} (h : Cold k x) (u : Hot l z) (e : x*y=z) :
    Hot (k+l) y := by
  obtain ⟨v,b,t⟩ := h
  have a := b.join u
  rw [←e,←Rat.mul_assoc,Rat.mul_comm v,t] at a
  simpa using a
end Exact
