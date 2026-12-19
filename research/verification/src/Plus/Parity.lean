import Plus.Legal
/-! Odd rational units suffice. No assumption about unique factorisation
and no numerical valuation bound enters the proof. -/
namespace Peel
set_option maxHeartbeats 1500000
def Odd (x : Rat) := ∃ a b : Int, a%2=1 ∧ b%2=1 ∧ x*b=a
theorem oddmul (a b : Int) (x : a%2=1) (y : b%2=1) : (a*b)%2=1 := by
  rw [Int.mul_emod,x,y];decide

theorem Odd.mul {x y} (u : Odd x) (v : Odd y) : Odd (x*y) := by
  obtain ⟨a,b,l,r,h⟩ := u
  obtain ⟨c,d,m,n,j⟩ := v
  refine ⟨a*c,b*d,oddmul _ _ l m,oddmul _ _ r n,?_⟩
  rw [Rat.intCast_mul,Rat.intCast_mul,←h,←j];grind
theorem Odd.cancel {x y} (u : Odd x) (v : Odd (x*y)) : Odd y := by
  obtain ⟨a,b,l,r,h⟩ := u
  obtain ⟨c,d,m,n,j⟩ := v
  refine ⟨c*b,a*d,oddmul _ _ m r,oddmul _ _ l n,?_⟩
  rw [Rat.intCast_mul,Rat.intCast_mul,←h,←j];grind
theorem oddInt (a : Int) (ha : a%2=1) : Odd (a:Rat) := ⟨a,1,ha,rfl,by simp⟩
theorem oddOne : Odd 1 := by simpa using oddInt 1 rfl
theorem oddEven {x : Rat} (h : Odd x) (k : Int) (he : k%2=0) : ¬Odd ((k:Rat)*x) := by
  rintro ⟨a,b,l,r,t⟩
  obtain ⟨c,d,m,n,j⟩ := h
  have g : a*d=k*(c*b) := by
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,←j,←t]
    grind
  have hg := oddmul a d l n
  rw [g,Int.mul_emod,he,Int.zero_mul] at hg
  contradiction

namespace Frame
def TypeA (f : Frame) (x : Rat) := ∃ v, Odd v ∧ x=f.N*v
def TypeB (f : Frame) (x : Rat) := Odd (2*f.N*x)
def TypeD (f : Frame) (x : Rat) := Odd (4*f.N*x)
variable (f : Frame)
theorem AtoB {x y} (hx : f.TypeA x) (h : Odd (2*x*y)) : f.TypeB y := by
  obtain ⟨v,o,rfl⟩ := hx
  apply o.cancel
  rw [show v*(2*f.N*y)=2*(f.N*v)*y by grind];exact h

theorem BtoA {x y} (hx : f.TypeB x) (h : Odd (2*x*y)) : f.TypeA y := by
  have hy := f.Npos
  refine ⟨y/f.N,?_,by rw [Rat.mul_comm,Rat.div_mul_cancel (by grind)]⟩
  apply Odd.cancel hx
  have e : y/f.N*f.N=y := Rat.div_mul_cancel (by grind)
  rw [show 2*f.N*x*(y/f.N)=2*x*y from by rw [←e]; have h1 := Rat.div_mul_cancel (a:=y) (b:=f.N) (by grind);grind]
  exact h

theorem DtoB {x y} (hx : f.TypeD x) (h : Odd (8*f.N^2*x*y)) : f.TypeB y := by
  apply Odd.cancel hx
  rw [show 4*f.N*x*(2*f.N*y)=8*f.N^2*x*y by grind];exact h
theorem BtoD {x y} (hx : f.TypeB x) (h : Odd (8*f.N^2*x*y)) : f.TypeD y := by
  apply Odd.cancel hx
  rw [show 2*f.N*x*(4*f.N*y)=8*f.N^2*x*y by grind];exact h

variable {n : Nat}
theorem oddR (h : f.N = (n:Rat)) (i : Nat) : Odd (2*(f.r-i)) := by
  have t := f.rad
  have u := oddInt (2*((n:Int)*n)-1-2*i) (by omega)
  simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,←h] at u
  rw [show 2*(f.r-i) = (2*(f.N*f.N)-1-2*i) by grind]
  exact u

theorem oddS (h : f.N = (n:Rat)) (i : Nat) : Odd (8*f.N^2*(f.s-i)) := by
  have m := congrArg (fun x : Rat => x^2) f.mul
  have t := congrArg (fun x : Rat => x*f.N^2) f.radD
  dsimp only at m t
  have u := oddInt (8*((n:Int)*n*((n:Int)*n-i))+1) (by omega)
  simp only [Rat.intCast_sub,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,←h] at u
  rw [show 8*f.N^2*(f.s-i)=8*(f.N*f.N*(f.N*f.N-i))+1 by grind]
  exact u

theorem oddH (h : f.N=(n:Rat)) : f.TypeB f.H := by
  have m := f.mul
  have u := oddInt (2*((n:Int)*n)+1) (by omega)
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,←h] at u
  unfold TypeB H
  rw [show 2*f.N*(f.N+f.p)=2*(f.N*f.N)+1 by grind]
  exact u

theorem tags (h : f.N=(n:Rat)) (i : Nat) (hi : (i:Rat)<f.r) :
    (i%2=0 → f.TypeA (f.A i) ∧ f.TypeB (f.B i)) ∧
    (i%2=1 → f.TypeB (f.A i) ∧ f.TypeA (f.B i)) := by
  induction i with
  | zero =>
    constructor
    · intro _
      have t := f.oddR h 0
      refine ⟨⟨1,oddOne,?_⟩,?_⟩
      · change f.N=f.N*1;grind
      · change Odd (2*f.N*f.W)
        rw [Rat.mul_assoc,f.root]
        rw [show f.r-(↑(0:Nat):Rat)=f.r by grind] at t;exact t
    · omega
  | succ i ih =>
    rw [cast1] at hi
    have l := ih (by grind)
    have t := f.oddR h (i+1)
    rw [cast1] at t
    have la : Odd (2*f.A i*f.A (i+1)) := by
      have eq := prod f.Npos i hi
      change f.A (i+1)*f.A i=_ at eq
      rw [show 2*f.A i*f.A (i+1)=2*(f.r-(i+1)) by grind]
      exact t
    have lb : Odd (2*f.B i*f.B (i+1)) := by
      have eq := prod f.wpos i hi
      change f.B (i+1)*f.B i=_ at eq
      rw [show 2*f.B i*f.B (i+1)=2*(f.r-(i+1)) by grind]
      exact t
    constructor
    · intro e
      obtain ⟨a,b⟩ := l.2 (by omega)
      exact ⟨f.BtoA a la,f.AtoB b lb⟩
    · intro e
      obtain ⟨a,b⟩ := l.1 (by omega)
      exact ⟨f.AtoB a la,f.BtoA b lb⟩

theorem dtags (h : f.N=(n:Rat)) (i : Nat) (hi : (i:Rat)<f.s) :
    (i%2=0 → f.TypeD (f.D i)) ∧ (i%2=1 → f.TypeB (f.D i)) := by
  induction i with
  | zero =>
    constructor
    · intro _
      apply f.BtoD (f.oddH h)
      have t := f.oddS h 0
      rw [show 8*f.N^2*f.H*f.D 0=8*f.N^2*(f.s-(0:Nat)) by rw [←f.D0];simp;grind]
      exact t
    · omega
  | succ i ih =>
    rw [cast1] at hi
    have l := ih (by grind)
    have t := f.oddS h (i+1)
    rw [cast1] at t
    have e : Odd (8*f.N^2*f.D i*f.D (i+1)) := by
      have a := prod f.dp i hi
      change f.D (i+1)*f.D i=_ at a
      rw [show 8*f.N^2*f.D i*f.D (i+1)=8*f.N^2*(f.s-(i+1)) by
        rw [Rat.mul_assoc, Rat.mul_comm (f.D i),a];grind]
      exact t
    constructor
    · intro k;exact f.BtoD (l.2 (by omega)) e
    · intro k;exact f.DtoB (l.1 (by omega)) e
end Frame
end Peel
