import Plus.Ring65Sides
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

theorem retreat (q : Box) : unturn (tight q) = tight (unturn q) := by
  simp only [unturn,tight,Box.mk.injEq];omega

def Tile (s : Int) (j a b c z : D) :=
  Compatible j a b c z ∧ ∀v w x y, Inside s v w x y j → Covers (hex s) (faces s v w x y j a b c z)

theorem tileP1 : Tile s N W S E N := by
  refine ⟨by simp [Compatible,Accept,LeftOK,RightOK,wind,orbit,nxt],?_⟩
  intro v w x y a t
  obtain ⟨ha,hb,hc,hz,e,n,l,r,_⟩ := a
  have lo := t.low;have hi := t.high
  simp only [faces,mass,Box.ind,region,mouth,orbit,wind,setBack,wing,retreat,exactTight]
  simp [Box.has,raw,unturn,center,spin,V.z,nxt,hex,toward,Deep] at ha hb hc hz e n l r ⊢
  grind (splits := 32)
#print axioms tileP1

end Ring65
