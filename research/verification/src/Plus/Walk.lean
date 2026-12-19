import Plus.Seed
open Poly Poly.Lengths Peel
namespace Exact
set_option maxHeartbeats 2000000
structure Law (N r : Nat) (A c S : Rat) : Prop where
  pn : 0<(N:Rat)
  pa : 0<A
  na : A*N=3
  pc : 0≤c
  nc : c*N=r
  gap : 2*c*S<2*A+c^2
def next (N r j : Nat) (q : Fr) : Fr :=
  if r=0 then (3*j*q.2,N*q.1) else ((6*N*j+r*r)*q.2,2*N*N*q.1)
variable {N r : Nat} {A c S x y z : Rat} {q : Fr}
theorem Law.read (a : Law N r A c S) (h : Reads q x) (j : Nat)
    (p : 0<z) (e : 2*x*z=2*j*A+c^2) : Reads (next N r j q) z := by
  have pn := a.pn
  have hn := a.na
  have nc := a.nc
  have l := Rat.mul_pos pn pn
  have u := h.num
  unfold next
  split
  next hr =>
    have t : c=0 := canc pn (by rw [nc,hr];grind)
    rw [t] at e
    refine ⟨p,by simp only [Rat.natCast_mul];exact Rat.mul_pos pn u,?_⟩
    simp only [Rat.natCast_mul,Rat.natCast_ofNat,←h.eq]
    have w := congrArg (fun s : Rat => s*N) e
    have v := congrArg (fun s => s*(j:Rat)) hn
    dsimp only at w v
    have b : z*(N:Rat)*x=3*j := by grind
    rw [show z*(N*(x*q.2))=z*N*x*q.2 by grind,b]
  next =>
    refine ⟨p,?_,?_⟩
    · simp only [Rat.natCast_mul,Rat.natCast_ofNat]
      exact Rat.mul_pos (by grind) u
    simp only [Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_add,←h.eq]
    have t : 2*(N:Rat)*N*x*z=6*N*j+(r:Rat)*r := by
      calc
        _ = (2*x*z)*N*N := by grind
        _ = 2*j*N*(A*N)+(c*N)*(c*N) := by rw [e];grind
        _ = _ := by rw [hn,nc];grind
    rw [←t];grind

theorem Law.dropStep (a : Law N r A c S) (j : Nat) (hj : 1≤j)
    (hx : c<x) (sx : x≤S) (e : 2*x*y=2*((j:Rat)+1)*A+c^2) :
    ∃ z : Rat, c<z ∧ z<y ∧ x*(y-z)=A ∧ 2*x*z=2*j*A+c^2 := by
  have pc := a.pc;have pa := a.pa
  have xp : 0<x := by grind
  let z := y-A/x
  have eq : x*(y-z)=A := by
    unfold z
    rw [show y-(y-A/x)=A/x by grind,Rat.mul_comm,Rat.div_mul_cancel (by grind)]
  have m : 2*x*z=2*j*A+c^2 := by grind
  have p : 0<A/x := by rw [Rat.div_def];exact Rat.mul_pos pa (Rat.inv_pos.mpr xp)
  have jt : (1:Rat)≤j := Rat.natCast_le_natCast.mpr hj
  have k := Rat.mul_le_mul_of_nonneg_right jt (Rat.le_of_lt pa)
  have w := Rat.mul_le_mul_of_nonneg_right sx pc
  have g := a.gap
  exact ⟨z,small xp (by grind),by unfold z;grind,eq,m⟩

structure Rest (A c S : Rat) (j : Nat) (q : Fr) (x y : Rat) : Prop where
  rx : Reads q x
  cx : c<x
  cy : c<y
  mass : 2*x*y=2*j*A+c^2
  smallX : x≤S
  smallY : y≤S

theorem walk (a : Law N r A c S) (stop : Nat) (hs : 1≤stop) (k : Nat)
    (h : Rest A c S (stop+k) q x y) :
    ∃ us u v, Names (peel N r stop k q).1 us ∧
      Rest A c S stop (peel N r stop k q).2 u v ∧
      (k=0 → u=x ∧ v=y) ∧ (1≤k → u<S ∧ (x<S ∨ 2≤k → v<S)) ∧
      ∀ ts, Plan A u v c ts → Plan A x y c (us.map (bar A) ++ ts) := by
  induction k generalizing q x y with
  | zero =>
    exact ⟨[],x,y,.nil,h,by simp,by omega,fun _ t => t⟩
  | succ k ih =>
    have e := h.mass
    rw [←Nat.add_assoc,cast1] at e
    obtain ⟨z,cz,zy,cut,m⟩ := a.dropStep (stop+k) (by omega) h.cx h.smallX e
    have lo := a.pc;have sy := h.smallY
    have nr := a.read h.rx (stop+k) (by grind : 0<z) m
    obtain ⟨us,u,v,b,w,t,l,f⟩ := ih (q:=next N r (stop+k) q) (x:=z) (y:=x)
      ⟨nr,cz,h.cx,by grind,by grind,h.smallX⟩
    rw [peel]
    refine ⟨x::us,u,v,Names.cons h.rx b,w,?_,?_,fun ts p =>
      remove h.cx cz a.pc cut a.pa (f ts p)⟩
    · omega
    · intro _
      by_cases j : k=0
      · have := t j;grind
      obtain ⟨f1,f2⟩ := l (by omega)
      exact ⟨f1,fun _ => f2 (.inl (by grind))⟩
#print axioms walk
end Exact
