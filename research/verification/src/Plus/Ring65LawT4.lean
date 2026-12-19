import Plus.Ring65Flags
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}


def quadraticT4 (s : Int) (k : Nat) (a b c d h1 h2 h5 h6 : Int) :=
  Balance s k
    (2*a*b - 2*a*d + b^2 - 2*b*c - 2*b*d + 2*c*d + d^2)
    (-b^2 + 2*b*c + 2*b*d + 2*b*s - c^2 - 2*c*d + 2*c*s - d^2 + 2*d*s + h1 + h6 + 2*s^2)
    (2*c^2 + 2*c*d - 4*c*s - 2*d*s - h2 - h6 + 2*s^2)
    (2*a*d - 2*a*s - c^2 - 2*c*d + 2*c*s + d^2 - 2*d*s + h2 - h5 + s^2)
    (-2*a*b + 2*a*s - 2*b*s - d^2 + 2*d*s - h1 + h5 + s^2)

theorem expandT4 (a b c d : Int) :
    Raw s k L W R N L a b c d =
      quadraticT4 s k a b c d (negSq (b)) (negSq (c)) (negSq (a + d)) (negSq (c + d)) := by
  simp [Raw,lastX,value,surface,cap,patch,orbit,wind,spin,nxt,quadraticT4]
  have h0 := negSq_flip (a)
  have h1 := negSq_flip (b)
  have h2 := negSq_flip (c)
  have h3 := negSq_flip (d)
  have h4 := negSq_flip (a + b)
  have h5 := negSq_flip (a + d)
  have h6 := negSq_flip (c + d)
  have h7 := negSq_flip (-b + c + d)
  apply Iff.of_eq
  congr 1 <;> grind

def signsT4 : List Flags :=
  [⟨false,false,false,false⟩,
   ⟨false,false,true,false⟩,
   ⟨false,true,false,false⟩,
   ⟨false,true,true,false⟩,
   ⟨false,true,true,true⟩,
   ⟨true,false,false,false⟩,
   ⟨true,false,true,false⟩,
   ⟨true,false,true,true⟩,
   ⟨true,true,false,false⟩,
   ⟨true,true,true,false⟩,
   ⟨true,true,true,true⟩]

def branchT4 (s : Int) (k : Nat) (z : Flags) :=
  ∃a b c d : Int,Range s L a b c d ∧ sign (b) (c) (a + d) (c + d)=z ∧
    quadraticT4 s k a b c d
    (sq z.p (b))
    (sq z.q (c))
    (sq z.r (a + d))
    (sq z.t (c + d))

theorem feasibleT4 {a b c d : Int} (u : Range s L a b c d) :
    sign (b) (c) (a + d) (c + d)∈signsT4 := by
  simp [Range,lastX] at u
  by_cases f1 : b<0 <;>
    by_cases f2 : c<0 <;>
    by_cases f5 : a + d<0 <;>
    by_cases f6 : c + d<0 <;>
    first | omega | (simp only [sign,f1,f2,f5,f6,decide_true,decide_false];decide)

theorem reduceT4 (u : System s k L W R N L) :
    ∃z∈signsT4,branchT4 s k z := by
  obtain ⟨a,b,c,d,h,e⟩ := u.raw (by simp [KnownSides,Known,TypeOK,orbit,wind,nxt])
  rw [expandT4] at e
  exact ⟨_,feasibleT4 h,a,b,c,d,h,rfl,by simpa only [sign,signed] using e⟩
#print axioms reduceT4

end Ring65
