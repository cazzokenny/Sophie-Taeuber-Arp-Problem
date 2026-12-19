import Plus.Step68Seam
namespace Seam68
open Cut68
set_option maxHeartbeats 900000
variable {V E : Type} [DecidableEq V] {s t : E → V} {z z' : V → Rat}
variable {w w' : E → Rat} {l : List E} {i : E}

theorem reverse (p : Moving s t z z' w w' l i) : Moving s t z' z w' w l i := by
  obtain ⟨u,f,g,e,v,b,c,d⟩ := p
  refine ⟨fun r => (u r).imp Eq.symm Eq.symm,g,f,?_,v,b,c,d.symm⟩
  intro j m
  obtain ⟨h,k,a⟩ := e j m
  exact ⟨k,h,a.symm⟩

theorem equal (p : Moving s t z z' w w' l i)
    (a : area s t z w i=area s t z' w' i) :
    ∀ j∈i::l, rise s t z j=rise s t z' j ∧ w j=w' j := by
  have e : ∀ j∈i::l, ordinary s t z z' w w' j := by
    intro j m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨p.2.1,p.2.2.1,a⟩
    exact p.2.2.2.1 _ m
  exact fun j m => seam p.1 (fun k n => .inr (e k n)) m (e j m)

theorem compareMark (p : Moving s t z z' w w' l i) :
    rise s t z i<rise s t z' i ↔ area s t z w i<area s t z' w' i := by
  refine ⟨fun h => ?_,increases p⟩
  by_cases e : area s t z w i=area s t z' w' i
  · have := (equal p e i (by simp)).1;grind
  by_cases r : area s t z' w' i<area s t z w i
  · have := increases (reverse p) r;grind
  grind

-- The two sides can have unrelated graphs. Only the two measurements
-- on the same side must use a common oriented graph and terminals.
theorem atMostOne {F U : Type} [DecidableEq U] {a b : F → U}
    {y y' : U → Rat} {v v' : F → Rat} {k : List F} {j : F}
    (p : Moving s t z z' w w' l i) (q : Moving a b y y' v v' k j)
    (e : rise s t z i=rise a b y j) (f : rise s t z' i=rise a b y' j)
    (g : area s t z w i + area a b y v j=area s t z' w' i + area a b y' v' j) :
    area s t z w i=area s t z' w' i ∧ area a b y v j=area a b y' v' j ∧
    (∀ r∈i::l, rise s t z r=rise s t z' r ∧ w r=w' r) ∧
    (∀ r∈j::k, rise a b y r=rise a b y' r ∧ v r=v' r) := by
  have h := compareMark p;have h' := compareMark q
  have c := compareMark (reverse p);have c' := compareMark (reverse q)
  have t₀ : area s t z w i=area s t z' w' i := by grind
  have t₁ : area a b y v j=area a b y' v' j := by grind
  exact ⟨t₀,t₁,equal p t₀,equal q t₁⟩
end Seam68
