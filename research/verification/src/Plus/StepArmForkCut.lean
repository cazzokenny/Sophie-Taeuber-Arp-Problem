import Plus.StepArmForkWidth
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


open HalfNet
variable {ps : List Box} {v : V}
def Inner (w h : Int) (v : V) := 0<v.x ∧ v.x<w ∧ 0<v.y ∧ v.y<h
def Fork (ps : List Box) (w h : Int) :=
  ∃ v, Inner w h v ∧ (full ps v ∨ reversedY ps v)

theorem noLeftFork (hp : IsPrime k) (l : 11≤k) (z : 0<s) (W : Width s k w)
    (G : Part s k (tile w h 0) ps) (d : Inner w h v) (u : v.z≤h)
    (f : full ps v) : False := by
  have y (p) (m : p∈ps) := sector (G.ok p m) (f.1 p m) (f.2.1 p m) (f.2.2 p m)
  unfold Inner at d
  unfold V.z at u
  obtain ⟨xs,_,a⟩ := subregion (q:=⟨v.x,w,0,v.y,v.x,w+v.y⟩) G
    (by simp only [Box.ok];omega)
    (by intro t x;simp only [tile,Box.has] at x ⊢;omega) (by
      intro p i t r ht hr m
      have A := y p i
      have B := subset G i r hr
      have := t.low;have := t.high;have := r.low;have := r.high
      simp only [tile,Box.has,HalfNet.upper,HalfNet.lower,leftOf,V.z] at A B ht hr m ⊢;omega)
  obtain ⟨ys,_,b⟩ := subregion (q:=⟨0,v.x,0,v.x+v.y,0,v.x+v.y⟩) G
    (by simp only [Box.ok];omega)
    (by intro t x;simp only [tile,Box.has] at x ⊢;omega) (by
      intro p i t r ht hr m
      have A := y p i
      have B := subset G i r hr
      have := t.low;have := t.high;have := r.low;have := r.high
      simp only [tile,Box.has,HalfNet.upper,HalfNet.lower,leftOf,V.z] at A B ht hr m ⊢;omega)
  have A := a.weightOf;have B := b.weightOf
  simp only [Junction.weight,Box.area] at A B
  exact W.prohibit (a:=v.x) (b:=v.y) (i:=xs.length) (j:=ys.length)
    hp l z d.1 d.2.1 (by grind) (by grind)

theorem noPositiveFork (hp : IsPrime k) (l : 11≤k) (z : 0<s)
    (W : Width s k w) (H : Width s k h)
    (G : Part s k (tile w h 0) ps) (d : Inner w h v)
    (f : full ps v) : False := by
  by_cases u : v.z≤h
  · exact noLeftFork hp l z W G d u f
  have A := moved Few.reflect (rotated G)
  rw [show Poly.mirror (tile w h 0)=tile h w 0 by simp [Poly.mirror,tile,Int.add_comm]] at A
  unfold Inner at d
  apply noLeftFork (v:=⟨h-v.y,w-v.x⟩) hp l z H A (by simp only [Inner];omega)
    (by simp only [V.z] at *;omega)
  refine ⟨?_,?_,?_⟩
  all_goals
    intro p m
    obtain ⟨q,b,rfl⟩ := List.mem_map.mp m
    obtain ⟨r,y,rfl⟩ := List.mem_map.mp b
    have := f.1 r y;have := f.2.1 r y;have := f.2.2 r y
    simp only [stopAt,Poly.mirror,half,move,turn,V.z] at *;omega

theorem noFork (hp : IsPrime k) (l : 11≤k) (z : 0<s)
    (W : Width s k w) (H : Width s k h)
    (G : Part s k (tile w h 0) ps) : ¬Fork ps w h := by
  rintro ⟨v,d,f|f⟩
  · exact noPositiveFork hp l z W H G d f
  apply noPositiveFork (v:=⟨w-v.x,h-v.y⟩) hp l z W H (rotated G)
    (by simp only [Inner] at *;omega)
  refine ⟨?_,?_,?_⟩
  all_goals
    intro p m
    obtain ⟨r,y,rfl⟩ := List.mem_map.mp m
    have := f.1 r y;have := f.2.1 r y;have := f.2.2 r y
    simp only [stopAt,half,move,turn,V.z] at *;omega
#print axioms noFork

end Arm05
