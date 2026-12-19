import Plus.StepSplit
open Poly
namespace Gaps05
set_option maxHeartbeats 1200000
variable {p : Nat} {a v d k : Int}

structure Factor (p : Nat) (k a v d : Int) : Prop where
  cls : d∈classes
  dual : core k/d∈classes
  left : ∃ t : Int, a=d*t^2
  right : ∃ t : Int, v=(p:Int)*(core k/d)*t^2
  recover : core k/(core k/d)=d
  unitP : ¬(p:Int)∣a

theorem factor (lp : 11≤p) (hk : 1≤k) (lk : k≤4)
    (ha : ¬(p:Int)∣a) (hv : (p:Int)∣v)
    (cop : a.natAbs.Coprime v.natAbs) {s : Int}
    (pos : 0<s) (eq : a*v=6*k*p*s^2) :
    ∃ d, Factor p k a v d := by
  obtain ⟨b,rfl⟩ := hv
  obtain ⟨m,n,u,l,r⟩ := coreLaw hk lk
  rw [Int.natAbs_mul] at cop
  have w : core k*(u*s)^2=a*b := by
    apply Int.eq_of_mul_eq_mul_left (show (p:Int)≠0 by omega)
    rw [r] at eq;grind
  obtain ⟨d,f,x,y,h,x1,y1⟩ := signedSplit cop.coprime_mul_left_right m (Int.mul_pos l pos) w
  have g : d≠0 := by intro e;rw [e,Int.zero_mul] at h;omega
  have t : f≠0 := by intro e;rw [e,Int.mul_zero] at h;omega
  have de : core k/d=f := Int.ediv_eq_of_eq_mul_right g h.symm
  refine ⟨d,divisor6 (Int.dvd_trans ⟨f,h.symm⟩ n),
    by rw [de];exact divisor6 (Int.dvd_trans ⟨d,by rw [←h,Int.mul_comm]⟩ n),
    ⟨x,x1⟩,⟨y,by rw [de,y1,Int.mul_assoc]⟩,?_,ha⟩
  rw [de,←h,Int.mul_ediv_cancel _ t]

theorem Factor.legendre (h : Factor p k a v d) (hp : IsPrime p) (lp : 11≤p) :
    (p:Int) ∣ a^(p/2)-sign (p%24) d := by
  obtain ⟨_,e⟩ := h.left
  exact readSign hp lp h.unitP h.cls e

theorem oddRead {u z : Int} (e : z=d*u^2) (l : z%2=1) :
    z%8=d%8 ∧ d%2=1 := by
  have n : ¬2∣u := by
    intro q
    obtain ⟨w,rfl⟩ := q
    have : z=2*(2*d*w^2) := by grind
    omega
  have f := ((Zig.sq8 u).resolve_left fun j => n j.1).2
  have g : z%8=d%8 := by rw [e,Int.mul_emod,f,Int.mul_one,Int.emod_emod]
  exact ⟨g,by omega⟩

theorem oddInverse {b : Int} (u : d∈classes) (h : d%2=1) (e : b%8=d%8) :
    liftOdd b=d := by
  unfold liftOdd;rw [e]
  simp only [classes,List.mem_cons,List.not_mem_nil] at u
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|w <;> first | decide | omega | contradiction

theorem Factor.binary (h : Factor p k a v d) (odd : p%2=1)
    (w : (a-v)%2=1) {u t : Int} (x : u%8=a%8) (y : t%8=v%8) :
    decode (p%24) k u t=d := by
  unfold decode;split
  · obtain ⟨_,e⟩ := h.left
    obtain ⟨g,l⟩ := oddRead e (by omega)
    exact oddInverse h.cls l (x.trans g)
  obtain ⟨z,e⟩ := h.right
  have e' : (p:Int)*v=core k/d*((p:Int)*z)^2 := by rw [e];grind
  have od : ((p:Int)*v)%2=1 := by
    rw [Int.mul_emod,show (p:Int)%2=1 by omega,Int.one_mul];omega
  obtain ⟨r,l⟩ := oddRead e' od
  have eq : ((↑(p%24:Nat):Int)*t)%8=(core k/d)%8 := by
    rw [←r,Int.mul_emod,y,Int.mul_emod (p:Int),show (↑(p%24:Nat):Int)%8=p%8 by omega]
  rw [oddInverse h.dual l eq,h.recover]

theorem read3 {u z : Int} (e : z=d*u^2) (l : z%3≠0) : z%3=d%3 := by
  have n : u%3≠0 := by
    intro h
    obtain ⟨w,rfl⟩ := Int.dvd_iff_emod_eq_zero.mpr h
    have : z=3*(3*d*w^2) := by grind
    omega
  have h : u^2%3=1 := by
    rw [show u^2=u*u by grind,Int.mul_emod]
    rcases (show u%3=1 ∨ u%3=2 by omega) with q|q <;> rw [q] <;> decide
  rw [e,Int.mul_emod,h,Int.mul_one,Int.emod_emod]

theorem Factor.trit (h : Factor p k a v d) :
    (a%3≠0 → a%3=d%3) ∧
    (v%3≠0 → v%3=(↑(p%24:Nat)*(core k/d))%3) := by
  obtain ⟨_,e⟩ := h.left
  obtain ⟨_,g⟩ := h.right
  refine ⟨read3 e,fun n => ?_⟩
  rw [read3 g n,Int.mul_emod,Int.mul_emod (↑(p%24:Nat)),
    show (↑(p%24:Nat):Int)%3=p%3 by omega]
end Gaps05
