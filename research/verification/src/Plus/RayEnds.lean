import Plus.RayFew
open Poly Junction Peel Few
namespace HalfNet
open D
set_option maxHeartbeats 2200000
variable {s : Int} {k : Nat} {ps : List Box} {v w : V} {d : D}

theorem endIn (h : deep s true v) (t : Cell) :
    (yC s v).has t ↔ (hex s).has t ∧ t.x<v.x ∧ t.z<v.z :=
  ((cutBoxes (v:=v) (s:=s) h).2.2.2 t).2.2

theorem nesting (a : deep s true v) (b : deep s true w) (y : v.y=w.y)
    (pos : 0<(yC s v).area) (ar : (yC s v).area=(yC s w).area) :
    yC s v=yC s w := by
  have x := (cutBoxes (v:=v) (s:=s) a).2.2.1
  have t := (cutBoxes (v:=w) (s:=s) b).2.2.1
  by_cases l : v.x≤w.x
  · apply included x t _ pos ar
    intro u;rw [endIn a,endIn b]
    rintro ⟨h,r,j⟩;exact ⟨h,by omega,by unfold V.z at *;omega⟩
  symm
  apply included t x _ (by omega) ar.symm
  intro u;rw [endIn a,endIn b]
  rintro ⟨h,r,j⟩;exact ⟨h,by omega,by unfold V.z at *;omega⟩

theorem impossibleEast (g : Part s 4 (hex s) ps) (b : Mesh s true ps)
    (h : Cross s true ps v w E) : False := by
  have z := hZones b h
  obtain ⟨a,i,c,_⟩ := h
  simp only [toward] at c
  have d : deep s true (Mv 0 w) := by simp only [deep,Mv,V.z] at i ⊢;omega
  have first : yC s v∈ps := by
    apply z.identify b z.zero (cutBoxes (s:=s) (v:=v) a).2.2.1
    intro t;rw [endIn a];simp only [inWin,hZ];grind
  have last : M 0 (yC s (Mv 0 w))∈ps := by
    apply z.identify b z.one ((actionM 0).ok _ (cutBoxes (s:=s) (v:=Mv 0 w) d).2.2.1)
    intro t
    have := t.low;have := t.high
    simp only [M,Mv,yC,V.z,Box.has,inWin,hex,hZ,deep] at i ⊢
    grind
  have iso := (actionM 0).iso (yC s (Mv 0 w))
  apply noncongruent g first last
  · intro l
    have := congrArg Box.a l
    simp only [M,yC,Mv,V.z] at this
    simp only [deep] at i;omega
  have A := g.areas _ first
  have B := g.areas _ last
  unfold weight at A B
  rw [←iso.sameArea] at B
  norm_cast at A B
  have eq : (yC s v).area=(yC s (Mv 0 w)).area := by omega
  have pos : 0<(yC s v).area := by
    have := Int.mul_pos b.pos b.pos;grind
  rw [nesting a d c.1 pos eq]
  exact iso
end HalfNet
