import Std
open Std Lean.Grind
namespace Mixed
set_option maxHeartbeats 1600000
structure Six (K : Type) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K

variable {K : Type} [Field K]
def C (p : Six K) : Six K :=
  ⟨p.f+p.b-p.a,p.a+p.c-p.b,p.b+p.d-p.c,p.c+p.e-p.d,p.d+p.f-p.e,p.e+p.a-p.f⟩
def sum (p : Six K) := p.a+p.b+p.c+p.d+p.e+p.f
def dot (p q : Six K) := p.a*q.a+p.b*q.b+p.c*q.c+p.d*q.d+p.e*q.e+p.f*q.f
def form (p q : Six K) := dot (C p) q
def area (p : Six K) := form p p
def minus (r s : K) (p q : Six K) : Six K :=
  ⟨r*p.a-s*q.a,r*p.b-s*q.b,r*p.c-s*q.c,r*p.d-s*q.d,r*p.e-s*q.e,r*p.f-s*q.f⟩
def kernel (p : Six K) :=
  p.c=p.b-p.a ∧ p.d= -p.a ∧ p.e= -p.b ∧ p.f=p.a-p.b

theorem sumC (p : Six K) : sum (C p)=sum p := by simp only [sum,C];grind
theorem sumMinus (r s : K) (p q : Six K) :
    sum (minus r s p q)=r*sum p-s*sum q := by simp only [sum,minus];grind
theorem polarized (r s : K) (p q : Six K) :
    area (minus r s p q)=r^2*area p+s^2*area q-2*r*s*form p q := by
  simp only [area,form,C,dot,minus];grind
theorem signature (p : Six K) :
    (sum p)^2-6*area p =
      2*((p.a+p.d-(p.b+p.e))^2+(p.b+p.e-(p.c+p.f))^2+(p.c+p.f-(p.a+p.d))^2)
       +3*(p.a-p.b+p.c-p.d+p.e-p.f)^2 := by
  simp only [area,form,C,dot,sum];grind

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
def below (p q : Six K) :=
  p.a≤q.a ∧ p.b≤q.b ∧ p.c≤q.c ∧ p.d≤q.d ∧ p.e≤q.e ∧ p.f≤q.f
def sides (p : Six K) :=
  0≤p.a ∧ 0≤p.b ∧ 0≤p.c ∧ 0≤p.d ∧ 0≤p.e ∧ 0≤p.f

theorem monotone {p q l : Six K} (u : sides l) (h : below p q) :
    dot l p≤dot l q := by
  obtain ⟨a,b,c,d,e,f⟩ := u
  obtain ⟨a1,b1,c1,d1,e1,f1⟩ := h
  have := OrderedRing.mul_le_mul_of_nonneg_left a1 a
  have := OrderedRing.mul_le_mul_of_nonneg_left b1 b
  have := OrderedRing.mul_le_mul_of_nonneg_left c1 c
  have := OrderedRing.mul_le_mul_of_nonneg_left d1 d
  have := OrderedRing.mul_le_mul_of_nonneg_left e1 e
  have := OrderedRing.mul_le_mul_of_nonneg_left f1 f
  unfold dot;grind

theorem nonneg (p : Six K) : 6*area p≤(sum p)^2 := by
  have a := signature p
  have := OrderedRing.sq_nonneg (a:=p.a+p.d-(p.b+p.e))
  have := OrderedRing.sq_nonneg (a:=p.b+p.e-(p.c+p.f))
  have := OrderedRing.sq_nonneg (a:=p.c+p.f-(p.a+p.d))
  have := OrderedRing.sq_nonneg (a:=p.a-p.b+p.c-p.d+p.e-p.f)
  grind

theorem kill {x y z t : K} (a : 0^2-6*0=2*(x^2+y^2+z^2)+3*t^2) : x=0 ∧ y=0 ∧ t=0 := by
  have := OrderedRing.sq_nonneg (a:=x)
  have := OrderedRing.sq_nonneg (a:=y)
  have := OrderedRing.sq_nonneg (a:=z)
  have := OrderedRing.sq_nonneg (a:=t)
  have squeeze {u : K} (m : u^2=0) : u=0 := by
    by_cases v : u=0
    · exact v
    have := OrderedRing.sq_pos v;grind
  have k : x^2=0 ∧ y^2=0 ∧ t^2=0 := by clear squeeze;grind
  exact ⟨squeeze k.1,squeeze k.2.1,squeeze k.2.2⟩

theorem zeroCase {p : Six K} (e : sum p=0) (w : area p=0) : kernel p := by
  have a := signature p;rw [e,w] at a
  obtain ⟨z,v,g⟩ := kill a
  unfold kernel;unfold sum at e;grind

theorem perimeter {p : Six K} (h : sides (C p)) (e : 0<area p) : 0<sum p := by
  have b : 0≤sum (C p) := by unfold sum;unfold sides at h;grind
  rw [sumC] at b
  have v := nonneg p
  by_cases a : sum p=0
  · rw [a] at v;grind
  grind

theorem key (p q : Six K) :
    sum q^2*area p+sum p^2*area q≤2*sum q*sum p*form p q := by
  have h := nonneg (minus (sum q) (sum p) p q)
  rw [sumMinus,polarized] at h;grind
end Mixed
