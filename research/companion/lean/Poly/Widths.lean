import Poly.Geometry
namespace Poly
def X (p : Box) := p.b-p.a
def Y (p : Box) := p.d-p.c
def Z (p : Box) := p.f-p.e
def L (p : Box) := p.e-p.a-p.c
def R (p : Box) := p.b+p.d-p.f
theorem unorderedCuts (a b c d : Int) (s : a+b=c+d)
    (q : a^2+b^2 = c^2+d^2) : a = c ∨ a = d := by
  have h : 2*((a-c)*(a-d))=0 := by grind
  have hh : (a-c)*(a-d) = 0 := by omega
  rcases Int.mul_eq_zero.mp hh with u|v <;> omega
theorem areaTurn (p : Box) : (turn p).area = p.area := by unfold Box.area; simp only [turn]; grind
theorem areaMirror (p : Box) : (mirror p).area = p.area := by unfold Box.area; simp only [mirror]; grind
theorem alignedDims (p q : Box) (a : p.area = q.area) (x : X p = X q)
    (y : Y p = Y q) (z : Z p = Z q) : Cong p q := by
  have s : L p + R p = L q + R q := by unfold X Y Z at *; unfold L R; omega
  have v : 2*X p*Y p - (L p)^2 - (R p)^2 = 2*X q*Y q - (L q)^2 - (R q)^2 := a
  rw [x,y] at v
  have k := unorderedCuts (L p) (R p) (L q) (R q) s (by omega)
  simp only [X,Y,Z] at x y z
  unfold L R at k
  rcases k with h|h
  · have w : move p (q.a-p.a) (q.c-p.c) = q := by
      cases q; simp only [move,Box.mk.injEq] at *; omega
    exact w ▸ Cong.move _ _ _
  · have w : move (turn (turn (turn p))) (q.a+p.b) (q.c+p.d) = q := by
      cases q; simp only [move,turn,Box.mk.injEq] at *; omega
    exact .trans (.turn _) (.trans (.turn _) (.trans (.turn _) (w ▸ Cong.move _ _ _)))
def sameDims (p q : Box) := X p = X q ∧ Y p = Y q ∧ Z p = Z q
def anyOrder (p q : Box) := sameDims p q ∨ sameDims (turn p) q ∨
  sameDims (turn (turn p)) q ∨ sameDims (mirror p) q ∨
  sameDims (turn (mirror p)) q ∨ sameDims (turn (turn (mirror p))) q
theorem widthsComplete (p q : Box) (a : p.area = q.area) (m : anyOrder p q) : Cong p q := by
  rcases m with h|h|h|h|h|h
  · exact alignedDims _ _ a h.1 h.2.1 h.2.2
  · exact .trans (.turn _) (alignedDims _ _ (by rw [areaTurn,a]) h.1 h.2.1 h.2.2)
  · exact .trans (.turn _) (.trans (.turn _) (alignedDims _ _ (by rw [areaTurn,areaTurn,a]) h.1 h.2.1 h.2.2))
  · exact .trans (.mirror _) (alignedDims _ _ (by rw [areaMirror,a]) h.1 h.2.1 h.2.2)
  · exact .trans (.mirror _) (.trans (.turn _) (alignedDims _ _ (by rw [areaTurn,areaMirror,a]) h.1 h.2.1 h.2.2))
  · exact .trans (.mirror _) (.trans (.turn _) (.trans (.turn _) (alignedDims _ _ (by rw [areaTurn,areaTurn,areaMirror,a]) h.1 h.2.1 h.2.2)))
#print axioms widthsComplete
end Poly
