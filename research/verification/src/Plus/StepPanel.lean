import Plus.StepMinimum
open Poly Peel
namespace Guill05
set_option maxHeartbeats 1300000
variable {p n : Nat} {u r v d f h : Rat}

def panel (n : Nat) (u d : Rat) : List Shape :=
  if n=1 then [.trap u] else [rect u d,.trap u]

theorem panelCut (hn : 1≤n) (kn : n≤2) (a : 0<u) (b : u<r)
    (e : p*u*(2*r-u)=6*(n:Rat)) (l : 0<d) (w : p*u*d=3)
    (sm : p*u^2<6) : Cut p (.trap u r) (panel n u d) := by
  rcases (show n=1 ∨ n=2 by omega) with rfl|rfl
  · exact Cut.trap a b (by simpa using e)
  simp only [Rat.natCast_ofNat] at e
  have z : u<r-d := by
    have k : 0<p*u := Rat.lt_of_mul_lt_mul_right (b:=p*u) (by grind) (Rat.le_of_lt l)
    exact Peel.small k (by grind)
  have y : Cut p (.trap u (r-d+d)) ([rect u d]++[Shape.trap u]) :=
    .leg (.box a l w) (.trap a z (by grind))
  rw [show r-d+d=r by grind] at y
  exact y

theorem panelLength (hn : 1≤n) (kn : n≤2) : (panel n u d).length=n := by
  rcases (show n=1 ∨ n=2 by omega) with rfl|rfl <;> rfl

theorem distinctBoxes (a : u≠v) (b : p*u*v<3) (e : p*u*d=3) :
    rect u d≠rect v f := by
  simp only [rect,Rat.min_def,Rat.max_def]
  split <;> split <;> grind

theorem panels (m n : Nat) (a : u≠v) (b : u≠h) (k : v≠h)
    (e : rect u d≠rect v f) :
    (panel m u d ++ panel n v f ++ [Shape.trap h]).Nodup := by
  unfold panel
  split <;> split <;> simp [a,b,k,e]
  all_goals unfold rect at *;simp_all

theorem span (l : 0<u) (q : 0<v) (lp : 11≤p)
    (sm : p*(u+v)^2<6) : p*u^2<6 ∧ p*v^2<6 ∧ p*u*v<3 := by
  have t := Rat.natCast_pos.mpr (show 0<p by omega)
  have := Rat.mul_pos t (Rat.mul_pos l q)
  have := Rat.mul_pos t (Rat.mul_pos l l)
  have := Rat.mul_pos t (Rat.mul_pos q q)
  grind

def bar (p : Nat) (u : Rat) := 3/(p*u)
def last (p : Nat) (h : Rat) := bar p h + h/2

theorem barLaw (lp : 11≤p) (l : 0<u) : 0<bar p u ∧ p*u*bar p u=3 := by
  have t := Rat.mul_pos (Rat.natCast_pos.mpr (show 0<p by omega)) l
  unfold bar
  exact ⟨by rw [Rat.div_def];exact Rat.mul_pos (by decide) (Rat.inv_pos.mpr t),
    by rw [Rat.mul_comm,Rat.div_mul_cancel (by grind)]⟩

theorem lastLaw (lp : 11≤p) (l : 0<h) (sm : p*h^2<6) :
    h<last p h ∧ p*h*(2*last p h-h)=6 := by
  have t := Rat.mul_pos (Rat.natCast_pos.mpr (show 0<p by omega)) l
  have e := (barLaw lp l).2
  have g := Rat.div_mul_cancel (a:=h) (by decide : (2:Rat)≠0)
  unfold last
  exact ⟨Peel.small t (by grind),by grind⟩
end Guill05
