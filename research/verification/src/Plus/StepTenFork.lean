import Plus.StepTenMath
open Poly Peel Junction HalfNet Arm05 
open Few (SepX SepY SepZ Part Central)
namespace Ten04
set_option maxHeartbeats 4000000
variable {p q r : Box} {s w h t : Int} {ps qs : List Box} {v : V} {i j : Nat}

def Width10 (s w : Int) := w=s ∨ 10*w=9*s
theorem Width10.prohibit {a b : Int} (z : 0<s) (D : Width10 s w)
    (r : 0<a) (t : a<w) (E : 10*((w-a)*b)=3*i*s^2)
    (F : 10*(a*(a+2*b))=6*j*s^2) : False := by
  let W := (w:Rat)/s
  let x := (a:Rat)/s
  let y := (b:Rat)/s
  have sp := castPos z
  have A : W*s=w := Rat.div_mul_cancel (by grind)
  have B : x*s=a := Rat.div_mul_cancel (by grind)
  have C : y*s=b := Rat.div_mul_cancel (by grind)
  have f := congrArg (fun v : Int => (v:Rat)) E
  have g := congrArg (fun v : Int => (v:Rat)) F
  simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_add,Rat.intCast_pow,Rat.intCast_ofNat,
    Rat.intCast_natCast,←A,←B,←C] at f g
  have U : (10:Rat)*(W-x)*y=3*(i:Rat) := canc (Rat.mul_pos sp sp) (by grind)
  have V : (10:Rat)*x*(x+2*y)=6*(j:Rat) := canc (Rat.mul_pos sp sp) (by grind)
  have lo : 0<x := small sp (by have := castPos r;grind)

  have hi : x<W := small sp (by have := Rat.intCast_lt_intCast.mpr t;grind)
  have U' := congrArg (fun v : Rat => v*x) U
  have V' := congrArg (fun v : Rat => v*(W-x)) V
  dsimp only at U' V'
  rcases D with p|p
  · have M : W=1 := by apply canc sp;rw [A,p];grind
    obtain ⟨a,r,u,_⟩ := Trap.denominator (k:=10) (m:=1)
      (i:=-6*((i:Int)+j)) (j:=6*(j:Int)) lo (by rw [M] at hi;simpa) free10
      (by simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_neg,Rat.intCast_ofNat,
          Rat.intCast_natCast,Rat.natCast_ofNat];rw [M] at U' V';grind)
    omega
  have M : 10*W=9 := by
    have t0 := congrArg (fun z : Int => (z:Rat)) p
    simp only [Rat.intCast_mul,Rat.intCast_ofNat,←A] at t0
    apply canc sp;grind
  apply nonroot (i:=i) (j:=j) (x:=10*x) (by grind) (by grind)
  have m1 := congrArg (fun z : Rat => z*(x^2)) M
  have m2 := congrArg (fun z : Rat => z*x*y) M
  have m3 := congrArg (fun z : Rat => z*j) M
  dsimp only at m1 m2 m3
  grind

theorem leftTen (z : 0<s) (W : Width10 s w)
    (G : Part s 10 (tile w h 0) ps) (d : Inner w h v) (u : v.z≤h)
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
    z d.1 d.2.1 (by grind) (by grind)

theorem positiveTen (z : 0<s)
    (W : Width10 s w) (H : Width10 s h)
    (G : Part s 10 (tile w h 0) ps) (d : Inner w h v)
    (f : full ps v) : False := by
  by_cases u : v.z≤h
  · exact leftTen z W G d u f
  have A := moved Few.reflect (rotated G)
  rw [show Poly.mirror (tile w h 0)=tile h w 0 by simp [Poly.mirror,tile,Int.add_comm]] at A
  unfold Inner at d
  apply leftTen (v:=⟨h-v.y,w-v.x⟩) z H A (by simp only [Inner];omega)
    (by simp only [V.z] at *;omega)
  refine ⟨?_,?_,?_⟩
  all_goals
    intro p m
    obtain ⟨q,b,rfl⟩ := List.mem_map.mp m
    obtain ⟨r,y,rfl⟩ := List.mem_map.mp b
    have := f.1 r y;have := f.2.1 r y;have := f.2.2 r y
    simp only [stopAt,Poly.mirror,half,move,turn,V.z] at *;omega

theorem forkTen (z : 0<s)
    (W : Width10 s w) (H : Width10 s h)
    (G : Part s 10 (tile w h 0) ps) : ¬Fork ps w h := by
  rintro ⟨v,d,f|f⟩
  · exact positiveTen z W H G d f
  apply positiveTen (v:=⟨w-v.x,h-v.y⟩) z W H (rotated G)
    (by simp only [Inner] at *;omega)
  refine ⟨?_,?_,?_⟩
  all_goals
    intro p m
    obtain ⟨r,y,rfl⟩ := List.mem_map.mp m
    have := f.1 r y;have := f.2.1 r y;have := f.2.2 r y
    simp only [stopAt,half,move,turn,V.z] at *;omega

end Ten04
