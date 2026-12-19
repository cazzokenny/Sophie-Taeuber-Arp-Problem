import Plus.NarMeasure
open Poly Peel
namespace Narrow
set_option maxHeartbeats 2100000
variable {p : Nat} {k R W L r w m a b i D : Int}

theorem dimSub (p : 0<D) (x y : Int) : dim D (x-y)=dim D x-dim D y := by
  have l := Rat.intCast_lt_intCast.mpr p
  apply canc (show (0:Rat)<D by grind)
  rw [show (dim D x-dim D y)*D=dim D x*D-dim D y*D by grind,restore p,restore p,restore p,Rat.intCast_sub]

theorem dimTwo (p : 0<D) (x y : Int) : dim D (x+2*y)=dim D x+2*dim D y := by
  have l := Rat.intCast_lt_intCast.mpr p
  apply canc (show (0:Rat)<D by grind)
  rw [Rat.add_mul,Rat.mul_assoc (2:Rat),restore p,restore p,restore p]
  simp only [Rat.intCast_add,Rat.intCast_ofNat,Rat.intCast_mul]

theorem Frame.budget (s : Frame p k R W L) (h : m≤k) :
    (12*k).toNat<p ∧ 2∣(12*k).toNat ∧ 3*m.toNat<(12*k).toNat := by
  have := s.light;have := s.kpos;omega

theorem Frame.noY (s : Frame p k R W L) (h : m≤k) :
    ¬JunctionAt (L*p) W m := by
  rintro ⟨x,y,i,j,l,d,_,a,b,_,t,v⟩
  have T := s.normProduct a t
  have V := s.normProduct (show 0<2*j by omega) v
  rw [dimSub s.side] at T
  rw [dimTwo s.side,asNat (by omega),Rat.intCast_mul,Rat.intCast_ofNat] at V
  exact straight (j:=j.toNat) s.hp (s.budget h).1 s.normal
    (dimPos s.side l) (dimOrder s.side d) T (by rw [asNat b];grind)

theorem Frame.noBase (s : Frame p k R W L) (t : 0<m) (h : m≤k)
    (q : W<r) (e : W*(2*r-W)=2*m*(L*p)) : ¬Parallel (L*p) W r m := by
  rintro ⟨v,i,l,d,a,b,z⟩
  have u := s.normProduct (show 0<2*i by omega) z
  have g : dim (4*R*p) (2*r-v)=2*dim (4*R*p) r-dim (4*R*p) v := by
    rw [dimSub s.side]
    have o := dimTwo s.side 0 r
    simp only [Int.zero_add] at o
    have f : dim (4*R*p) 0=0 := by unfold dim;rw [Rat.div_def];grind
    rw [f] at o;grind
  rw [g,asNat (by omega),Rat.intCast_mul,Rat.intCast_ofNat] at u
  obtain ⟨m1,m2,m3⟩ := s.budget h
  apply Narrow.noBase (i:=i.toNat) s.hp s.large m1 m2 (by omega) (by omega) m3
    (s.normalArea t e) (dimPos s.side (show 0<r-v by omega))
  rw [dimSub s.side,asNat a];grind
end Narrow
