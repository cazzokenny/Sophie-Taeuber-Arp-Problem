import Plus.NarStair
namespace Strip
open Poly Patch15 Narrow
set_option maxHeartbeats 2300000
variable {p : Nat} {A x y u v k R W L s : Int} {n : Nat}

theorem sameBox (a : x*y=u*v) (b : x+y=u+v) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  by_cases g : x=u
  · exact .inl ⟨g,by omega⟩
  have t : x=v := Int.eq_of_mul_eq_mul_left (show x-u≠0 by omega) (by grind)
  exact .inr ⟨t,by omega⟩

def OnePair (A w r k : Int) :=
  ∃ (ts : List Key) (d : Int),
    (ts.length:Int)+1=k ∧ ts.Nodup ∧ Key.box d ∈ ts ∧
    Free A (.trap w r) (ts++[.box d]) ∧ Sector A w r (ts++[.box d])

theorem attach (f : Frame p k R W L) (z : R=k*s) (l : k=(n:Int)+3)
    (b : Almost p (L*p) W ((k-1)*(p*s)) n) :
    OnePair (L*p) W ((p+24*k)*R) k := by
  have y := f.rpos;have a := f.kpos
  have t := f.light;have q := f.large
  have s1 : 0<s := Int.lt_of_mul_lt_mul_left (a:=k) (by grind) (by omega)
  have q1 := Int.mul_lt_mul_of_pos_right f.narrow s1
  have h : W< (p+24*k)*R-(k-1)*(p*s) := by rw [f.width,z];grind
  have e : W*(2*((p+24*k)*R-(k-1)*(p*s))-W)=2*(L*p) := by rw [f.width,f.area,z];grind
  obtain ⟨ts,d,bb,dd,m,j,g⟩ := b
  obtain ⟨u,v,_,_,_,_,_,r,_⟩ := g _ m
  subst d
  have o : Key.trap W∉ts := by
    intro w
    obtain ⟨_,_,_,_,_,_,_,z,_⟩ := g _ w
    contradiction
  have l1 := Int.mul_pos (show 0<k-1 by omega) (Int.mul_pos (show 0<(p:Int) by omega) s1)
  have z1 := Free.endT t.2.1 h e
  refine ⟨Key.trap W::ts,u+v,by rw [List.length_cons];omega,List.nodup_cons.mpr ⟨o,dd⟩,
    List.mem_cons_of_mem _ m,?_,Sector.leg rfl h e bb.2.2.1⟩
  have g1 := Free.leg t.2.1 l1 bb.1 z1
  rw [show (p+24*k)*R-(k-1)*(p*s)+(k-1)*(p*s)=(p+24*k)*R by omega] at g1
  exact g1
end Strip
