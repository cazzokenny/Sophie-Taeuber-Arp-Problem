import Plus.CubicFinish
import Plus.CubicScale
open Poly Poly.Edge Peel Junction
namespace Three.Grid
set_option maxHeartbeats 2400000

/-- Study 23, rational obstruction. An arbitrary common unit d is permitted.
The candidate tiles have independent supports and arbitrary partial contacts. -/
theorem rationalObstruction {p : Nat} (hp : IsPrime p) (lo : 11≤p)
    {s H : Int} (ps : 0<s) (ph : 0<H) {d : Rat} (pd : 0<d)
    (frame : Arm (p/3) p ((s:Rat)*d) ((H:Rat)*d))
    (x y z : Box) (a : x.ok) (b : y.ok) (c : z.ok)
    (cov : Covers (tile s H 0) [x,y,z]) (u : x.area=y.area) (v : y.area=z.area) :
    Cong x y ∨ Cong y z ∨ Cong z x := by
  have V : (tile s H 0).ok := by simp only [tile,Box.ok];omega
  have L : ∀ r ∈ [x,y,z],r.ok := by simp [a,b,c]
  have e := Few.areaSum V L cov
  have f : (tile s H 0).area=2*s*H := by simp only [Box.area,tile];grind
  rw [f] at e
  simp only [agg] at e
  by_cases h : Cong x y
  · exact .inl h
  by_cases k : Cong y z
  · exact .inr (.inl k)
  by_cases j : Cong z x
  · exact .inr (.inr j)
  exact False.elim (noThree (s:=s) (H:=H) (p:=x) (q:=y) (r:=z)
    ⟨suitable hp lo ps ph pd frame,⟨a,by omega⟩,⟨b,by omega⟩,⟨c,by omega⟩,h,k,j,cov⟩)
#print axioms rationalObstruction
end Three.Grid
