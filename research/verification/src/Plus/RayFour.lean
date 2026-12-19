import Plus.RayY
open Poly Junction Few
namespace HalfNet
set_option maxHeartbeats 1800000
variable {ps : List Box} {s : Int} {wide : Bool} {m : Nat} {p q : Box} {F : Cell → Nat}

def existsAt (s : Int) (wide : Bool) (F : Cell → Nat) (i : Nat) := ∃ t, inWin s wide t ∧ F t=i
structure Zones (s : Int) (wide : Bool) (ps : List Box) (F : Cell → Nat) : Prop where
  same : ∀ p∈ps, ∀ t u, p.has t → p.has u → F t=F u
  zero : existsAt s wide F 0
  one : existsAt s wide F 1
  two : existsAt s wide F 2
  three : existsAt s wide F 3

def owns (p : Box) (F : Cell → Nat) (i : Nat) := ∃ t,p.has t ∧ F t=i
theorem inZone (b : Mesh s wide ps) {i : Nat} (h : existsAt s wide F i) : ∃ p∈ps, owns p F i := by
  obtain ⟨t,l,g⟩ := h
  obtain ⟨p,m,a⟩ := b.cover t l
  exact ⟨p,m,t,a,g⟩

theorem differentZone (u : Zones s wide ps F) {i j : Nat} (k : i≠j)
    (g : p∈ps) (a : owns p F i) (b : owns q F j) : p≠q := by
  intro h;subst q
  obtain ⟨t,y,z⟩ := a
  obtain ⟨v,l,w⟩ := b
  have := u.same p g t v y l;grind

theorem occupy (b : Mesh s wide ps) (z : Zones s wide ps F) :
    ps.length=4 ∧ (∀ p∈ps, ∀ q∈ps, ∀ i,owns p F i → owns q F i → p=q) := by
  obtain ⟨a,ma,x⟩ := inZone b z.zero
  obtain ⟨c,mc,y⟩ := inZone b z.one
  obtain ⟨d,md,t⟩ := inZone b z.two
  obtain ⟨e,me,u⟩ := inZone b z.three
  have ac := differentZone z (by decide : 0≠1) ma x y
  have ad := differentZone z (by decide : 0≠2) ma x t
  have ae := differentZone z (by decide : 0≠3) ma x u
  have cd := differentZone z (by decide : 1≠2) mc y t
  have ce := differentZone z (by decide : 1≠3) mc y u
  have de := differentZone z (by decide : 2≠3) md t u
  have f1 := List.length_erase_of_mem ma
  have f2 := List.length_erase_of_mem ((List.mem_erase_of_ne ac.symm).mpr mc)
  have f3 := List.length_erase_of_mem ((List.mem_erase_of_ne cd.symm).mpr
    ((List.mem_erase_of_ne ad.symm).mpr md))
  have f4 := List.length_erase_of_mem ((List.mem_erase_of_ne de.symm).mpr
    ((List.mem_erase_of_ne ce.symm).mpr ((List.mem_erase_of_ne ae.symm).mpr me)))
  have f5 := List.length_pos_of_mem ((List.mem_erase_of_ne de.symm).mpr
    ((List.mem_erase_of_ne ce.symm).mpr ((List.mem_erase_of_ne ae.symm).mpr me)))
  have sz := b.size
  have mem (p : Box) (r : p∈ps) : p=a ∨ p=c ∨ p=d ∨ p=e := by
    by_cases j : p=a ∨ p=c ∨ p=d ∨ p=e
    · exact j
    have g := List.length_pos_of_mem ((List.mem_erase_of_ne (by grind : p≠e)).mpr
      ((List.mem_erase_of_ne (by grind : p≠d)).mpr ((List.mem_erase_of_ne (by grind : p≠c)).mpr
        ((List.mem_erase_of_ne (by grind : p≠a)).mpr r))))
    omega
  have sub (p : Box) (r : p∈ps) (i : Nat) (v : owns p F i) :
      (p=a ∧ i=0) ∨ (p=c ∧ i=1) ∨ (p=d ∧ i=2) ∨ (p=e ∧ i=3) := by
    have := mem p r
    have := fun g : i≠0 => differentZone z g r v x
    have := fun g : i≠1 => differentZone z g r v y
    have := fun g : i≠2 => differentZone z g r v t
    have := fun g : i≠3 => differentZone z g r v u
    grind
  refine ⟨by omega,?_⟩
  intro p r q l i h k
  have := sub p r i h;have := sub q l i k;grind

theorem Zones.identify (z : Zones s wide ps F) (b : Mesh s wide ps) {i : Nat}
    (h : existsAt s wide F i) (g : q.ok)
    (e : ∀ t, q.has t ↔ inWin s wide t ∧ F t=i) : q∈ps := by
  obtain ⟨p,r,w⟩ := inZone b h
  have eq : p=q := by
    apply Junction.ext (b.ok _ r) g
    intro t
    rw [e]
    constructor
    · intro l
      obtain ⟨u,h1,h2⟩ := w
      have hs := b.inside p r
      have := z.same p r t u l h1
      cases wide <;> simp only [withinWin,bounds,inWin,domain,Box.has,hex] at * <;> omega
    rintro ⟨l,k⟩
    obtain ⟨u,f,m⟩ := b.cover t l
    have := (occupy b z).2 _ r _ f i w ⟨t,m,k⟩
    rwa [this]
  rwa [←eq]
end HalfNet
