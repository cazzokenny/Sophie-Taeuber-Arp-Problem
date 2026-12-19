import Plus.RectBoard
import Plus.Sector
open Poly Peel Contact
namespace Rect
set_option maxHeartbeats 950000
variable {p n m k : Nat} {ts : List Box} {e : Box} {X Y : Rat}
theorem poleLength (_pr : IsPrime p) (k0 : 0<k) (kl : 12*k<p) (w : p*X=12*k)
    (y : Y≠0) (u : O p Y⁻¹) : ¬O p (X*Y) := by
  intro t
  have g : O p X := by
    apply (t.mul u).change
    rw [Rat.mul_assoc,Rat.mul_inv_cancel _ y];grind
  have f : p^1 ∣ 12*k := O.divides (k:=p) g
    (by rw [Rat.natCast_mul,Rat.natCast_ofNat,w]) (by simp)
  rw [Nat.pow_one] at f
  have := Nat.le_of_dvd (show 0<12*k by omega) f;omega

/-- Horizontal span W is X, and height at weight m is m*Y.
The two disjunctions allow an interchange of the measured lengths. -/
def retained (X Y : Rat) (m n : Nat) (e : Box) :=
  (X*e.w=X*terminal (n-1) ∨ (m:Rat)*Y*e.h=X*terminal (n-1)) ∨
  ((m:Rat)*Y*e.h=n*Y*terminal (n-1) ∨ X*e.w=n*Y*terminal (n-1))

def equalMate (ts : List Box) (e : Box) :=
  ∃ d, ([e,d].Sublist ts ∨ [d,e].Sublist ts) ∧ e.w=d.w ∧ e.h=d.h

theorem unflip (h : companion (ts.map Box.flip) e.flip) : equalMate ts e := by
  obtain ⟨d,u,v,w,t⟩ := h
  have f : (ts.map Box.flip).map Box.flip=ts := by
    simp only [List.map_map,show Box.flip ∘ Box.flip=id by funext x;rfl,List.map_id]
  refine ⟨d.flip,?_,t,?_⟩
  · rcases u with z|z
    · left;have r := z.map Box.flip;rw [f] at r;exact r
    · right;have r := z.map Box.flip;rw [f] at r;exact r
  · dsimp only [Box.flip] at v w
    simp only [Box.h,Box.flip,v,w]
theorem mate (h : companion ts e) : equalMate ts e := by
  obtain ⟨d,l,a,b,j⟩ := h
  exact ⟨d,l,by unfold Box.w;rw [a,b],j⟩

theorem moved (pr : IsPrime p) (lt : 12*k<p) (kn : k=n+1) (hn : 4≤n)
    (wp : 0<X) (hp : 0<Y) (w : p*X=12*k) (h : (4*(k:Rat))*Y=1)
    (b : Board m ts) (he : e∈ts) (size : m≤n) (hit : retained X Y m n e) :
    equalMate ts e := by
  have m0 := b.pos
  have p0 : 0<k := by omega
  have t := terminalPos (n-1)
  have ht := terminalUnit (n:=n-1) pr (by omega)
  have side := b.pair he pr (by omega)
  have y : O p Y := by
    have q := less pr (show 0<4*k by omega) (by omega)
    rw [Rat.natCast_mul,Rat.natCast_ofNat] at q
    apply q.change
    have u := Rat.natCast_pos.mpr (show 0<4*k by omega)
    rw [Rat.natCast_mul,Rat.natCast_ofNat] at u
    exact canc u (by rw [Rat.inv_mul_cancel _ (by grind)];grind)
  rcases hit with (f|f)|(f|f)
  · have eq : e.w=terminal (n-1) := canc wp (by rw [Rat.mul_comm, f, Rat.mul_comm])
    apply mate
    apply b.force he <;> rw [eq]
    · exact (terminalAtTwo _).trans (smallerFact _ (by omega)) (factnz _)
    · exact terminalEven n (by omega)
  · have g := ((O.natural p m).mul y).mul side.2
    rw [f] at g
    exact False.elim (poleLength pr p0 lt w (by grind) ht.2 g)
  · have eq : (m:Rat)*e.h=n*terminal (n-1) := canc hp (by grind)
    apply unflip
    apply b.flip.force (List.mem_map_of_mem he)
    · exact upperMoved size m0 eq
    · exact secondEven m n m0 size hn eq
  · have g := ((O.natural p n).mul y).mul ht.1
    rw [←f] at g
    exact False.elim (poleLength pr p0 lt w (Box.nz (b.good _ he)) side.1 g)

#print axioms moved
end Rect
