import Plus.DoubleCriteria
open Poly Contact Peel
namespace Fork
set_option maxHeartbeats 1600000
variable {k a b m n r s : Nat}
def Admits (k : Nat) := ∃ h u v : Rat, Domain h u v ∧ Compatible k h u v
theorem realize (p : 0<k) (g : Pair k a b m) (d : b≤a) : Admits k := by
  obtain ⟨l,r,z,y,t,w⟩ := g
  let u := (a:Rat)/k
  let v := (b:Rat)/k
  have P := Rat.natCast_pos.mpr p
  have e : u*k=a := Rat.div_mul_cancel (by grind)
  have f : v*k=b := Rat.div_mul_cancel (by grind)
  have L := Rat.natCast_pos.mpr l
  have R := Rat.natCast_pos.mpr r
  have S := Rat.natCast_le_natCast.mpr d
  have B := Rat.natCast_le_natCast.mpr z;rw [Rat.natCast_add] at B
  have q : Domain (u+v) u v :=
    ⟨small P (by grind),Rat.le_of_mul_le_mul_right (by grind) P,small P (by grind),
     Rat.le_of_mul_le_mul_right (by grind) P,by grind⟩
  exact ⟨_,_,_,q,mainFit p q ⟨a,b,m,r,d,z,y,t,w,by grind,by grind,by rw [Rat.natCast_add];grind⟩⟩

theorem possible (p : 0<k) (g : Pair k a b m) : Admits k := by
  by_cases v : b≤a
  · exact realize p g v
  apply realize (m:=m) p _ (show a≤b by omega)
  unfold Pair at *;rw [Nat.mul_comm b];grind

theorem triple (p : 0<k) (u : 3∣k) (z : Composite (k/3)) : Admits k := by
  obtain ⟨r,s,l,g,w⟩ := z
  have t : k=3*(r*s) := by omega
  have q := Nat.mul_le_mul_left r (show 2≤s by omega)
  have y := Nat.mul_le_mul_right s (show 2≤r by omega)
  exact possible p (show Pair k (3*r) (3*s) 3 from
    ⟨by omega,by omega,by omega,by rw [t];grind,by omega,by omega⟩)

theorem twoOdds (p : 0<k) (u : ¬3∣k) (z : TwoOdd k) : Admits k := by
  obtain ⟨r,q,a,b,l,h,ne,t,f⟩ := z
  have c : ¬q∣r := by
    intro e
    have := Nat.le_of_dvd (by omega : 0<r) e
    exact a.2 q (by omega) (by omega) (Nat.dvd_iff_mod_eq_zero.mp e)
  obtain ⟨s,w⟩ := t
  have m : q∣s := (Junction.cop b c).dvd_of_dvd_mul_left (by rw [←w];exact f)
  have ps : 0<s := Nat.pos_of_dvd_of_pos (show s∣k by rw [w];exact Nat.dvd_mul_left _ _) p
  have g := Nat.le_of_dvd ps m
  have l1 : ¬3∣r := fun e => u (Nat.dvd_trans e (show r∣k from ⟨s,w⟩))
  have l2 : ¬3∣s := fun e => u (Nat.dvd_trans e (show s∣k by rw [w];exact Nat.dvd_mul_left _ _))
  have l3 := a.2 2 (by omega) (by omega)
  have l4 := b.2 2 (by omega) (by omega)
  have q3 : q≠3 := by intro e;rw [e] at f;omega
  have yr : 5≤r := by omega
  have ys : 5≤s := by omega
  have y1 := Nat.mul_le_mul_left r (show 4≤s by omega)
  have y2 := Nat.mul_le_mul_right s (show 4≤r by omega)
  have z1 := Nat.mul_le_mul_left r (show s%3≤2 by omega)
  have z2 := Nat.mul_le_mul_left s (show r%3≤2 by omega)
  have o1 := Nat.mul_pos (show 0<r by omega) (show 0<s%3 by omega)
  have o2 := Nat.mul_pos ps (show 0<r%3 by omega)
  refine possible p (show Pair k (r*(s%3)) (s*(r%3)) ((r%3)*(s%3)) from
    ⟨o1,o2,by omega,?_,?_,?_⟩)
  · rw [w];grind
  · rw [Nat.mul_mod r,Nat.mod_mod]
  rw [Nat.mul_mod s,Nat.mod_mod,Nat.mul_comm (s%3)]

theorem rareNeeds (p : 2≤k) (f : Junction.Free k) (g : 14∣k) : Criterion k := by
  obtain ⟨t,e⟩ := g
  by_cases l : 3∣k
  · exact .inl ⟨l,2,7*(t/3),by decide,by omega,by omega⟩
  by_cases y : k=14
  · exact .inr (.inr y)
  have b : ¬2∣7*t := by
    intro g
    have := f 2 (by omega);omega
  exact .inr (.inl ⟨l,oddFactors f b (show 7*t∣k from ⟨2,by omega⟩) ⟨7,t,by decide,by omega,rfl⟩⟩)

theorem criterion (p : 2≤k) (f : Junction.Free k) : Admits k ↔ Criterion k := by
  have q : 0<k := by omega
  constructor
  · rintro ⟨h,u,v,b,g⟩
    rcases (doubleY q f b).mp g with ⟨U,V,M,l,r,y,t,a,c,_⟩|z
    · exact needs f (show Pair k U V M from ⟨by omega,l,y,t,a,c⟩)
    exact rareNeeds p f z.2.2.2
  rintro (⟨l,r⟩|⟨l,r⟩|e)
  · exact triple q l r
  · exact twoOdds q l r
  have a := Rat.div_mul_cancel (a:=3) (show (7:Rat)≠0 by grind)
  have c := Rat.div_mul_cancel (a:=4) (show (7:Rat)≠0 by grind)
  exact ⟨3/7,4/7,4/7,⟨by grind,by grind,by grind,by grind,by grind⟩,
    rareFit q ⟨by grind,by grind,by grind,by omega⟩⟩
#print axioms criterion
end Fork
