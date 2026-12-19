import Plus.SmallBoard
open Poly Peel Junction
namespace Few
set_option maxHeartbeats 1900000
variable {p q r : Box} {s : Int}
theorem notSquare {u : Int} (a : 0<u) (l : 0<s) (e : 3*u^2=2*s^2) : False := by
  let x := (u:Rat)/s
  have f := castPos l
  have h : x*s=u := Rat.div_mul_cancel (by grind)
  have y := congrArg (fun i : Int => (i:Rat)) e
  simp only [Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat,←h] at y
  have g := castPos a
  have m : 3*x^2=2 := canc (Rat.mul_pos f f) (by grind)
  obtain ⟨i,d,z,w,j⟩ := squareDen (k:=3) (i:=2) (x:=x)
    (Rat.le_of_mul_le_mul_right (by grind) f) (by simp [m])
  have := primeFree (p:=3) (by constructor;decide;intro a h k;rw [show a=2 by omega];decide) d w
  rw [show d=1 by omega] at j
  have t : x=i := by simpa using j
  have k : 3*(i:Int)^2=2 := Rat.intCast_inj.mp (by
    simp only [Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_pow,Rat.intCast_natCast,←t,m])
  omega

theorem Trio.noLow (g : Board s p q r) (a : p.f≤q.e) (b : p.f≤r.e) : False := by
  have f := g.bounds
  have h := g.first.1;unfold Box.ok at h
  have h1 : 0<p.f := by omega
  have l := g.pos
  have m := g.first.2
  have t : p=⟨0,min p.f s,0,min p.f s,0,p.f⟩ := by
    refine Junction.ext g.first.1 (by simp only [Box.ok];omega) ?_
    intro t
    have z := (g.split t).1
    have := t.low;have := t.high
    constructor
    · intro e;have := z.mpr (.inl e)
      simp only [Box.has,tile] at e this ⊢;omega
    intro v
    simp only [Box.has] at v
    have y := z.mp (by simp only [Box.has,tile];omega)
    rcases y with e|e|e
    · exact e
    all_goals unfold Box.has at e;omega
  rw [t] at m
  simp only [Box.area] at m
  by_cases d : p.f≤s
  · rw [Int.min_eq_left d] at m
    exact notSquare h1 l (by grind)
  rw [Int.min_eq_right (by omega : s≤p.f)] at m
  have := Int.mul_pos (show 0<p.f-s by omega) (show 0<3*s-p.f by omega)
  have := Int.mul_pos l l
  grind

def SepX (p q : Box) := p.b≤q.a ∨ q.b≤p.a
def SepY (p q : Box) := p.d≤q.c ∨ q.d≤p.c
def SepZ (p q : Box) := p.f≤q.e ∨ q.f≤p.e

theorem Trio.axis (g : Board s p q r) : SepX p q ∨ SepY p q ∨ SepZ p q := by
  have u := Few.separate g.first.1 g.second.1 (fun t e => ((g.split t).2 e).1)
  unfold Before at u;unfold SepX SepY SepZ;omega

theorem Trio.xx (g : Board s p q r) (a : SepX p q) (b : SepX p r) : False := by
  have y := g.first.1;unfold Box.ok at y
  have c := g.noLeft
  have d := g.half.noLeft
  have e := g.swap.noLeft
  have f := g.cycle.cycle.noLeft
  simp only [Few.half,move,turn,SepX] at *;grind

theorem Trio.yy (g : Board s p q r) (a : SepY p q) (b : SepY p r) : False :=
  g.mirror.xx a b

theorem Trio.zz (g : Board s p q r) (a : SepZ p q) (b : SepZ p r) : False := by
  have y := g.first.1;unfold Box.ok at y
  have c := g.noLow
  have d := g.half.noLow
  have e := g.swap.noLow
  have f := g.cycle.cycle.noLow
  simp only [Few.half,move,turn,SepZ] at *;grind
#print axioms Trio.zz
end Few
