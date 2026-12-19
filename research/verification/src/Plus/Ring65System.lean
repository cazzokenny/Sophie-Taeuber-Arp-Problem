import Plus.Ring65Classification
import Plus.Ring65Fees
import Plus.Ring65TileP2
import Plus.Ring65TileP3
import Plus.Ring65TileT1
import Plus.Ring65TileT2
import Plus.Ring65TileT3
import Plus.Ring65TileT4
import Plus.Ring65TileT5
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

theorem systemOf (r : Layout s k j r₁ r₂ r₃ r₄) (t : Tile s j r₁ r₂ r₃ r₄) :
    System s k j r₁ r₂ r₃ r₄ := by
  obtain ⟨F,v,w,x,y,a⟩ := r
  have b := a.inside t.1.1
  have u := t.2 _ _ _ _ b
  have p := a.paid t.1
  exact ⟨v,w,x,y,b,u,fun q m => (p q m).1,fees a.meter.pos p u⟩

theorem systems (r : Eight (Layout s k)) : Eight (System s k) := by
  cases r with
  | para1 h => exact .para1 (systemOf h tileP1)
  | para2 h => exact .para2 (systemOf h tileP2)
  | para3 h => exact .para3 (systemOf h tileP3)
  | trap1 h => exact .trap1 (systemOf h tileT1)
  | trap2 h => exact .trap2 (systemOf h tileT2)
  | trap3 h => exact .trap3 (systemOf h tileT3)
  | trap4 h => exact .trap4 (systemOf h tileT4)
  | trap5 h => exact .trap5 (systemOf h tileT5)

/-- A counterexample supplies an integral solution in one of eight
families. The scale is exactly the side of the original hexagon. -/
theorem reduction (u : Narrow04.Index k) (g : Dissection s k ps)
    (b : Division (hex s) qs) (j : Joins ps qs) (l : 2≤qs.length) (h : qs.length≤5) :
    qs.length=5 ∧ Eight (System s k) := by
  have w := layouts u g b j l h
  exact ⟨w.1,systems w.2⟩

theorem countOrSystem (u : Narrow04.Index k) (g : Dissection s k ps) {n : Nat}
    (w : Weave.Count s ps n) : 1+5*n≤k ∨ Eight (System s k) := by
  by_cases h : 1+5*n≤k
  · exact .inl h
  obtain ⟨qs,b,j,l,_⟩ := Weave.excess u g w (by omega)
  exact .inr (reduction u g b j (by omega) (by omega)).2

theorem finish (u : Narrow04.Index k) (g : Dissection s k ps)
    (r : ¬Eight (System s k)) : NoSmall (hex s) ps ∧
      ∃n,Weave.Count s ps n ∧ 0<n ∧ 1+5*n≤k ∧
        (k=10 → n=1 ∧ ∀v w,active (hex s) (cuts (hex s) ps) v →
          active (hex s) (cuts (hex s) ps) w → Weave.Walk s ps v w) ∧
        (k=11 ∨ k=13 → n≤2) ∧ (k=17 → n≤3) := by
  have ns := needed u g (fun l => r (systems l))
  obtain ⟨n,w,i,l,m,b,c⟩ := Weave.ifNoSmall (inputGrid (Join20.equalOfPerfect g)).1 ns
  rw [g.count] at i l m b c
  exact ⟨ns,n,w,l (by have := g.nontrivial;omega),i,m,b,c⟩
#print axioms reduction
#print axioms countOrSystem
#print axioms finish

end Ring65
