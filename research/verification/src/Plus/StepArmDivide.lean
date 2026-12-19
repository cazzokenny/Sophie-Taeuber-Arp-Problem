import Plus.StepArmBars
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


open HalfNet
variable {ps : List Box} {n : Nat}

theorem crossSplit (z : 0<s) (l : 0<k) (G : Part s k (tile w h 0) ps)
    (u : Cross ps w) : Separate s k ps.length w h := by
  obtain ⟨d,j,f,m⟩ := u
  have v := G.valid
  simp only [tile,Box.ok] at v
  obtain ⟨xs,_,a⟩ := subregion (q:=tile d h 0) G (by simp only [tile,Box.ok];omega)
    (by intro t x;simp only [Box.has,tile] at x ⊢;omega) (by
      intro p k t y b c e
      have := m _ k
      have := subset G k _ c
      have := y.low;have := y.high
      simp only [tile,Box.has] at b c e this ⊢
      have r := subset G k _ c
      simp only [tile,Box.has] at r;omega)
  obtain ⟨ys,_,b⟩ := subregion (q:=move (tile (w-d) h 0) d 0) G
    (by simp only [move,tile,Box.ok];omega)
    (by intro t x;simp only [Box.has,tile,move] at x ⊢;omega) (by
      intro p k t y b c e
      have r := m _ k
      have g := subset G k _ c
      have := y.low;have := y.high
      simp only [move,tile,Box.has] at b c e g ⊢;omega)
  have X : Bar s k xs.length d h := ⟨_,a,rfl⟩
  have Y : Bar s k ys.length (w-d) h := (packedIff (.move _ d 0)).mpr ⟨_,b,rfl⟩
  exact ⟨d,w-d,_,_,by omega,splitLength z l ⟨ps,G,rfl⟩ (by omega) X Y,X,Y⟩

theorem sideSplit (z : 0<s) (l : 0<k) (G : Part s k (tile w h 0) ps)
    (u : Side ps w h) : Separate s k ps.length w h ∨ Separate s k ps.length h w := by
  rcases u with t|⟨d,b,e,m⟩
  · exact .inl (crossSplit z l G t)
  have g := moved Few.reflect G
  rw [show Poly.mirror (tile w h 0)=tile h w 0 by simp [Poly.mirror,tile,Int.add_comm]] at g
  right
  have a : Cross (ps.map Poly.mirror) h := by
    refine ⟨d,b,e,?_⟩
    intro p y;obtain ⟨q,c,rfl⟩ := List.mem_map.mp y
    exact m q c
  simpa using crossSplit z l g a

end Arm05
