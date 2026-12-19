import Plus.ThinBands
import Plus.PrimeP
open Contact Poly Peel
namespace Thin
set_option maxHeartbeats 1400000
/-- Vertical sections of a rational dissection. An inactive tile contributes
the same dummy endpoint to both lists. At a vertical edge use its right side.
Equality of multisets also permits arbitrarily many simultaneous contacts. -/
structure Sector (k : Nat) (δ : Rat) (ts : List Tile) : Prop where
  good : ∀ a∈ts, a.ok δ
  slices : ∀ x : Rat, ((if 0≤x ∧ x<1 then k+δ-2*δ*x else 0)::
      ts.map (fun a => a.lower δ x)).Perm (0::ts.map (fun a => a.upper δ x))

def exactlyTwo (ts : List Tile) :=
  ∃ a b xs, ts.Perm (a::b::xs) ∧ ¬a.para ∧ ¬b.para ∧ ∀ c∈xs, Tile.para c

variable {p D k : Nat} {δ : Rat} {ts : List Tile}
theorem Sector.cover (w : Sector k δ ts) : Cover k δ (ts.map (Tile.project δ)) := by
  intro x
  have e := perm (w.slices x) (fun t => t)
  rw [cons,cons] at e
  have u := w.good
  have t : total (ts.map (Tile.project δ)) (fun a => a.column δ x)=
      total (ts.map (fun a => a.upper δ x)) (fun t => t)-
      total (ts.map (fun a => a.lower δ x)) (fun t => t) := by
    clear w e
    induction ts with
    | nil => simp only [List.map_nil,nil];grind
    | cons a xs ih =>
      simp only [List.forall_mem_cons] at u
      simp only [List.map_cons,cons,ih u.2,sectionArea u.1]
      grind
  rw [t,boardArea];grind

theorem exclusion (hp : IsPrime p) (u : 0<D) (v : D<p)
    (scale : (p:Rat)*δ=D) (s : Sector k δ ts) : ¬exactlyTwo ts := by
  rintro ⟨a,b,xs,e,f,g,l⟩
  have m : ∀ t∈a::b::xs, Tile.ok t δ := fun t ht => s.good t (e.mem_iff.mpr ht)
  simp only [List.forall_mem_cons] at m
  obtain ⟨u1,u2⟩ := projected m.1
  obtain ⟨v1,v2⟩ := projected m.2.1
  refine twoExceptions (xs:=xs.map (Tile.project δ)) (k:=k) hp u v scale u1 v1
    (fun r => f (u2.mp r)) (fun r => g (v2.mp r)) ?_ ?_
  · intro c h
    obtain ⟨t,y,rfl⟩ := List.mem_map.mp h
    have r := projected (m.2.2 t y)
    exact ⟨r.2.mpr (l _ y),r.1⟩
  intro x
  exact (perm (e.map (Tile.project δ)).symm _).trans (s.cover x)

def eight := [254744,289779,716677,833152,1198076,1575863,1657303,1692338]
theorem eightSectors (w : k∈eight)
    (s : Sector k (↑(24*k^2:Nat)/119989756886297) ts) : ¬exactlyTwo ts := by
  have g : eight.all (fun i => decide (0<24*i^2 ∧ 24*i^2<119989756886297)) = true := by decide +kernel
  have e := of_decide_eq_true (List.all_eq_true.mp g k w)
  refine exclusion Cert.primeP e.1 e.2 ?_ s
  rw [Rat.natCast_ofNat,Rat.mul_comm,Rat.div_mul_cancel (by grind)]
#print axioms exclusion
#print axioms eightSectors
end Thin
