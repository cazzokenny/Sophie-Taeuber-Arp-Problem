import Plus.StepQuadPair
open Poly HalfNet
namespace Quad05
open HalfNet.D
set_option maxHeartbeats 3000000
variable {ps : List Box} {v w u : V} {P p q r : Box} {d e : D}

variable {F : Cell → Nat}
def occupied (P : Box) (F : Cell → Nat) (i : Nat) := ∃ t, P.has t ∧ F t=i
structure Stripes (P : Box) (ps : List Box) (F : Cell → Nat) : Prop where
  same : ∀ p∈ps, ∀ t u, p.has t → p.has u → F t=F u
  zero : occupied P F 0
  one : occupied P F 1
  two : occupied P F 2
  three : occupied P F 3

def colored (p : Box) (F : Cell → Nat) (i : Nat) := ∃ t,p.has t ∧ F t=i
theorem chooseTile (b : Web P ps) {i : Nat} (h : occupied P F i) : ∃ p∈ps, colored p F i := by
  obtain ⟨t,l,g⟩ := h
  obtain ⟨p,m,a⟩ := b.cover t l
  exact ⟨p,m,t,a,g⟩

theorem distinctTiles (u : Stripes P ps F) {i j : Nat} (k : i≠j)
    (g : p∈ps) (a : colored p F i) (b : colored q F j) : p≠q := by
  intro h;subst q
  obtain ⟨t,y,z⟩ := a
  obtain ⟨v,l,w⟩ := b
  have := u.same p g t v y l;grind

theorem assign (b : Web P ps) (sz : ps.length≤4) (z : Stripes P ps F) :
    ps.length=4 ∧ (∀ p∈ps, ∀ q∈ps, ∀ i,colored p F i → colored q F i → p=q) := by
  obtain ⟨a,ma,x⟩ := chooseTile b z.zero
  obtain ⟨c,mc,y⟩ := chooseTile b z.one
  obtain ⟨d,md,t⟩ := chooseTile b z.two
  obtain ⟨e,me,u⟩ := chooseTile b z.three
  have ac := distinctTiles z (by decide : 0≠1) ma x y
  have ad := distinctTiles z (by decide : 0≠2) ma x t
  have ae := distinctTiles z (by decide : 0≠3) ma x u
  have cd := distinctTiles z (by decide : 1≠2) mc y t
  have ce := distinctTiles z (by decide : 1≠3) mc y u
  have de := distinctTiles z (by decide : 2≠3) md t u
  have f1 := List.length_erase_of_mem ma
  have f2 := List.length_erase_of_mem ((List.mem_erase_of_ne ac.symm).mpr mc)
  have f3 := List.length_erase_of_mem ((List.mem_erase_of_ne cd.symm).mpr
    ((List.mem_erase_of_ne ad.symm).mpr md))
  have f4 := List.length_erase_of_mem ((List.mem_erase_of_ne de.symm).mpr
    ((List.mem_erase_of_ne ce.symm).mpr ((List.mem_erase_of_ne ae.symm).mpr me)))
  have f5 := List.length_pos_of_mem ((List.mem_erase_of_ne de.symm).mpr
    ((List.mem_erase_of_ne ce.symm).mpr ((List.mem_erase_of_ne ae.symm).mpr me)))
  have mem (p : Box) (r : p∈ps) : p=a ∨ p=c ∨ p=d ∨ p=e := by
    by_cases j : p=a ∨ p=c ∨ p=d ∨ p=e
    · exact j
    have g := List.length_pos_of_mem ((List.mem_erase_of_ne (by grind : p≠e)).mpr
      ((List.mem_erase_of_ne (by grind : p≠d)).mpr ((List.mem_erase_of_ne (by grind : p≠c)).mpr
        ((List.mem_erase_of_ne (by grind : p≠a)).mpr r))))
    omega
  have sub (p : Box) (r : p∈ps) (i : Nat) (v : colored p F i) :
      (p=a ∧ i=0) ∨ (p=c ∧ i=1) ∨ (p=d ∧ i=2) ∨ (p=e ∧ i=3) := by
    have := mem p r
    have := fun g : i≠0 => distinctTiles z g r v x
    have := fun g : i≠1 => distinctTiles z g r v y
    have := fun g : i≠2 => distinctTiles z g r v t
    have := fun g : i≠3 => distinctTiles z g r v u
    grind
  refine ⟨by omega,?_⟩
  intro p r q l i h k
  have := sub p r i h;have := sub q l i k;grind

end Quad05
