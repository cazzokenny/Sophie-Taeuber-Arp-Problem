import Plus.Step68Comparison
import Plus.Step68Affine
import Plus.SquareFree
namespace Seam68
set_option maxHeartbeats 1800000
structure Column where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  H : Rat

def rem (x : Column) := x.b*(x.H-x.d)
structure Valid (x : Column) : Prop where
  horizontal : 0<x.a ∧ x.a<x.b ∧ x.b<1
  vertical : 0<x.c ∧ x.c<x.d ∧ x.d<x.H
  first : x.a*x.d=1
  second : (1-x.a)*x.c=1
  third : (x.d-x.c)*(x.b-x.a)=1
  fourth : (1-x.b)*(x.H-x.c)=1

variable {x y : Column}
theorem leftover (p : Valid x) : rem x=x.H-4 := by
  obtain ⟨_,_,a,b,c,d⟩ := p;unfold rem;grind

theorem eliminated (p : Valid x) : (1-2*x.a)*x.b=x.a*(2-3*x.a) ∧
    (1-x.a)*(1-3*x.a)*rem x=(2-3*x.a)*(4*x.a-1) := by
  rw [leftover p]
  obtain ⟨_,_,a,b,c,d⟩ := p
  have f : (x.d-x.c)*(x.a*(1-x.a))=1-2*x.a := by
    rw [show (x.d-x.c)*(x.a*(1-x.a))=x.a*x.d*(1-x.a)-(1-x.a)*x.c*x.a by grind,a,b];grind
  have g : (1-2*x.a)*x.b=x.a*(2-3*x.a) := by
    have z : (1-2*x.a)*(x.b-x.a)=x.a*(1-x.a) := by
      rw [←f,show (x.d-x.c)*(x.a*(1-x.a))*(x.b-x.a) =
          (x.d-x.c)*(x.b-x.a)*(x.a*(1-x.a)) by grind,c];grind
    grind
  have k : (1-x.a)*(1-3*x.a)=(1-2*x.a)*(1-x.b) := by grind
  have r : (1-x.a)*(1-3*x.a)*(x.H-x.c)=1-2*x.a := by
    rw [k,Rat.mul_assoc,d];grind
  have t : (1-x.a)*(1-3*x.a)*x.c=1-3*x.a := by
    rw [show (1-x.a)*(1-3*x.a)*x.c=(1-x.a)*x.c*(1-3*x.a) by grind,b];grind
  exact ⟨g,by grind⟩

theorem increasing (p : Valid x) (q : Valid y) (r : x.a<y.a) : x.b<y.b := by
  have h := p.horizontal;have j := q.horizontal
  have l := p.vertical;have k := q.vertical
  have a := strict h.1 (show 0<y.d by grind) r (p.first.trans q.first.symm)
  have b := strict (show 0<1-y.a by grind) l.1 (show 1-y.a<1-x.a by grind)
    (q.second.trans p.second.symm)
  have c := strict (show 0<y.d-y.c by grind) (show 0<x.b-x.a by grind)
    (show y.d-y.c<x.d-x.c by grind) (q.third.trans p.third.symm)
  grind

theorem same (p : Valid x) (q : Valid y) (e : x.b=y.b) : x=y := by
  have h := p.horizontal
  have k : x.a=y.a := by have := increasing p q;have := increasing q p;grind
  have a := p.first.trans q.first.symm
  have b := p.second.trans q.second.symm
  have c := p.fourth.trans q.fourth.symm
  rw [←k] at a b;rw [←e] at c
  have s := Cut68.prodInj h.1 (a:=x.d) (b:=y.d) (by grind)
  have t := Cut68.prodInj (show 0<1-x.a by grind) (a:=x.c) (b:=y.c) (by grind)
  have u := Cut68.prodInj (show 0<1-x.b by grind) (a:=x.H) (b:=y.H) (by grind)
  cases x;cases y;grind

theorem no34 (x : Rat) (h : 0≤x) (q : x^2=34) : False := by
  obtain ⟨n,d,p,g,j⟩ := Junction.squareDen (k:=1) (i:=34) h (by rw [q];decide +kernel)
  have e : d=1 := by
    have := Nat.le_of_dvd (by decide : 0<1) g;rw [Nat.pow_two] at this
    have := Nat.mul_le_mul_left d p;omega
  rw [e] at j
  have k : x=(n:Rat) := by simpa using j
  rw [k,←Rat.natCast_pow] at q
  have r : n^2=34 := Rat.natCast_inj.mp (q.trans (by decide +kernel))
  by_cases a : n≤5
  · have := Nat.pow_le_pow_left a 2;omega
  have := Nat.pow_le_pow_left (show 6≤n by omega) 2;omega

theorem irrational (x : Rat) (h : 27*x^2-26*x+5=0) : False := by
  by_cases a : 0≤27*x-13
  · exact no34 _ a (by grind)
  exact no34 (13-27*x) (by grind) (by grind)

theorem noHalf (p : Valid x) : rem x+rem x≠1 := by
  intro h
  have e := (eliminated p).2
  apply irrational x.a
  have q : (1-x.a)*(1-3*x.a)=2*((2-3*x.a)*(4*x.a-1)) := by
    rw [←e,show 2*((1-x.a)*(1-3*x.a)*rem x)=(1-x.a)*(1-3*x.a)*(rem x+rem x) by grind,h]
    grind
  grind

theorem step (p : Valid x) (q : Valid y) (a : rem x+rem y=1) : 1/x.b≠1/y.b := by
  intro e
  have h := p.horizontal;have k := q.horizontal
  have b : 1/x.b*x.b=1 := Rat.div_mul_cancel (by grind)
  have c : 1/y.b*y.b=1 := Rat.div_mul_cancel (by grind)
  rw [←e] at c
  have t : x.b=y.b := by
    have u : 1/x.b*x.b*y.b=1/x.b*y.b*x.b := by grind
    rw [b,c] at u;grind
  have := same p q t
  subst y;exact noHalf p a
end Seam68
