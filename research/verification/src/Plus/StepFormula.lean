import Plus.StepWindow
open Poly Peel Gaps05 Guill05
namespace Density05
set_option maxHeartbeats 1800000
variable {p i j n : Nat} {x y z : Rat}
theorem Profile.scaled (f : Profile p i j x y z) (sm : (z-x)^2<6*p) :
    Recipe p i j (x/p) (y/p) (z/p) := by
  have t := Rat.natCast_pos.mpr (show 0<p by have := f.ready.large;omega)
  have q (w : Rat) := Rat.div_mul_cancel (a:=w) (show (p:Rat)≠0 by grind)
  have a := q x;have b := q y;have c := q z
  have r := f.different sm
  have := f.one;have := f.two;have := f.three
  refine ⟨Peel.small t (by grind),Peel.small t (by grind),Peel.small t (by grind),
    canc t ?_,canc t ?_,Peel.small t ?_,?_⟩
  · rw [show p*((y/p)^2-(x/p)^2)*p=(y/p*p)^2-(x/p*p)^2 by grind,b,a,f.first]
  · rw [show p*((z/p)^2-(y/p)^2)*p=(z/p*p)^2-(y/p*p)^2 by grind,c,b,f.second]
  · rw [show p*(z/p-x/p)^2*p=(z/p*p-x/p*p)^2 by grind,a,c];exact sm
  intro m
  apply r
  rw [←a,←b,←c];grind

theorem Profile.panel (f : Profile p i j x y z) (sm : (z-x)^2<6*p) :
    Realizes p (1+i+j) (z/p-x/p) (x/p+Guill05.last p (z/p-x/p)) := by
  obtain ⟨_,lp,il,ir,jl,jr⟩ := f.ready
  exact build lp (by omega) (by omega) (by omega) (by omega) (f.scaled sm)

theorem fitsWindow (f : Profile p i j x y z) (sm : (z-x)^2<6*p)
    (lo : 21<2*(z-x)) : Fits p (1+i+j) := by
  have r := f.panel sm
  have h := f.ready
  have lp := h.large
  have il : 1≤i := by have := h.il;omega
  have ir : i≤2 := by have := h.ir;omega
  have jr : j≤2 := by have := h.jr;omega
  refine ⟨by omega,_,_,r,?_⟩
  obtain ⟨ts,g,_,l⟩ := r
  obtain ⟨w,_,e⟩ := g.measure h.prime lp
  let H := z/p-x/p
  let W := x/p+Guill05.last p H
  have q : p*H*W=3*(↑(1+i+j:Nat):Rat) := by
    rw [l] at e
    change p*(2*H*W)=_ at e
    grind
  have m := Rat.natCast_le_natCast.mpr (show 1+i+j≤5 by omega)
  rw [Rat.natCast_ofNat] at m
  have t := Rat.natCast_pos.mpr (show 0<p by omega)
  have u : p*H=z-x := by
    unfold H
    have r (a : Rat) := Rat.div_mul_cancel (a:=a) (show (p:Rat)≠0 by grind)
    have := r z;have := r x;grind
  have b : p*H^2<6 := (f.scaled sm).small
  exact Rat.le_of_mul_le_mul_right (c:=p*H) (show (H+W)*(p*H)≤2*(p*H) by grind) (by grind)

theorem plane (h : Parameters p i j) (g : Gaps p i j) : Has p (1+i+j) := by
  obtain ⟨_,_,_,f,z⟩ := Density05.short h g
  exact ⟨by have := h.il;omega,_,_,f.panel z⟩

theorem inside (h : Parameters p i j) (lp : 19≤p) (g : Gaps p i j) : Fits p (1+i+j) := by
  obtain ⟨_,_,_,f,z,r⟩ := near h lp g
  exact fitsWindow f z r

/-- A threshold formulation handles the empty minimum without a sentinel. -/
theorem atMost (hp : IsPrime p) (lp : 11≤p) :
    (∃ m, m≤n ∧ Has p m) ↔ Need p n := by
  constructor
  · rintro ⟨_,h,g⟩;exact (necessity hp lp g).up h
  rintro ⟨i,j,l,r,a,b,k,g⟩
  exact ⟨_,k,plane ⟨hp,lp,by omega,by omega,by omega,by omega⟩ g⟩

theorem inHex (hp : IsPrime p) (lp : 19≤p) :
    (∃ m, m≤n ∧ Fits p m) ↔ Need p n := by
  constructor
  · rintro ⟨_,h,g⟩;exact (necessity hp (by omega) g.has).up h
  rintro ⟨i,j,l,r,a,b,k,g⟩
  exact ⟨_,k,inside ⟨hp,by omega,by omega,by omega,by omega,by omega⟩ lp g⟩

theorem transport (P Q : Nat → Prop)
    (h : ∀ n, (∃ m, m≤n ∧ P m) ↔ (∃ m, m≤n ∧ Q m)) :
    Minimum P n → Minimum Q n := by
  rintro ⟨g,k⟩
  have u (m : Nat) (l : Q m) : n≤m := by
    obtain ⟨t,v,r⟩ := (h m).mpr ⟨m,Nat.le_refl _,l⟩
    exact Nat.le_trans (k t r) v
  obtain ⟨m,r,t⟩ := (h n).mp ⟨n,Nat.le_refl _,g⟩
  exact ⟨by rwa [Nat.le_antisymm (u m t) r],u⟩

theorem sameMinimum (hp : IsPrime p) (lp : 19≤p) :
    Minimum (Has p) n ↔ Minimum (Fits p) n := by
  have u (m : Nat) := (atMost (n:=m) hp (by omega)).trans (inHex hp lp).symm
  exact ⟨transport _ _ u,transport _ _ (fun m => (u m).symm)⟩
#print axioms sameMinimum
end Density05
