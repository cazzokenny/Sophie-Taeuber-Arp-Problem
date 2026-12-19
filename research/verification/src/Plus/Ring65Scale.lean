import Plus.Ring65Recheck
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

variable {t : Shape} {a b c d g h₀ w₀ a' b' c' d' : Int} {mask : Flags}

theorem scaleFee {m : Nat} (v : Fee s k m a) (g : Int) : Fee (g*s) k m (g^2*a) := by
  refine ⟨v.1,v.2.1,?_⟩
  rw [show (k:Int)*(g^2*a)=g^2*(k*a) by grind,v.2.2];grind

theorem adjust (v : Balance s k h₀ a b c d) (g : Int)
    (e : w₀=g^2*h₀) (i : a'=g^2*a) (j : b'=g^2*b) (o : c'=g^2*c) (p : d'=g^2*d) :
    Balance (g*s) k w₀ a' b' c' d' := by
  obtain ⟨_,_,_,_,_,l,u,a₀,b₀,c₀,d₀⟩ := v
  rw [e,i,j,o,p]
  exact ⟨_,_,_,_,_,l,scaleFee u g,scaleFee a₀ g,scaleFee b₀ g,scaleFee c₀ g,scaleFee d₀ g⟩

theorem branchSquare (m : Bool) (g a : Int) : sq m (g*a)=g^2*sq m a := by
  cases m <;> simp [sq] <;> grind

theorem amplify (e : equations k t mask s a b c d) (g : Int) :
    equations k t mask (g*s) (g*a) (g*b) (g*c) (g*d) := by
  cases t <;>
    simp only [equations,quadraticP1,quadraticP2,quadraticP3,quadraticT1,quadraticT2,quadraticT3,quadraticT4,quadraticT5,←Int.mul_add,branchSquare] at e ⊢ <;>
      apply adjust e g <;> grind

def delta (t : Shape) : Int := if axis t=N then 0 else 1

theorem centralFee (e : equations k t mask s a b c d) :
    ∃i,Fee s k i ((2*(c-a)+delta t*(d-b))*(d-b)) := by
  cases t <;> simp [delta,axis,equations,quadraticP1,quadraticP2,quadraticP3,quadraticT1,quadraticT2,quadraticT3,quadraticT4,quadraticT5] at e ⊢ <;>
    obtain ⟨i,_,_,_,_,_,l,_⟩ := e <;>
      refine ⟨i,l.1,l.2.1,?_⟩ <;> have := l.2.2 <;> grind
#print axioms amplify
#print axioms centralFee

end Ring65
