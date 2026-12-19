import Plus.Ring65Flags
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}


def quadraticP3 (s : Int) (k : Nat) (a b c d h1 h3 h5 h7 : Int) :=
  Balance s k
    (2*a*b - 2*a*d - 2*b*c + 2*c*d)
    (4*b*s - c^2 + 2*c*s + h1 + h7 + 2*s^2)
    (2*b*c - 2*b*s + c^2 - 2*c*d - 2*c*s - d^2 + 2*d*s + h3 - h7 + s^2)
    (2*a*d - 2*a*s + 2*d^2 - 4*d*s - h3 - h5 + 2*s^2)
    (-2*a*b + 2*a*s - 2*b*s - d^2 + 2*d*s - h1 + h5 + s^2)

theorem expandP3 (a b c d : Int) :
    Raw s k N W R E L a b c d =
      quadraticP3 s k a b c d (negSq (b)) (negSq (d)) (negSq (a + d)) (negSq (b + c)) := by
  simp [Raw,lastX,value,surface,cap,patch,orbit,wind,spin,nxt,quadraticP3]
  have h0 := negSq_flip (a)
  have h1 := negSq_flip (b)
  have h2 := negSq_flip (c)
  have h3 := negSq_flip (d)
  have h4 := negSq_flip (a + b)
  have h5 := negSq_flip (a + d)
  have h6 := negSq_flip (c + d)
  have h7 := negSq_flip (b + c)
  apply Iff.of_eq
  congr 1 <;> grind

def signsP3 : List Flags :=
  [⟨false,false,false,false⟩,
   ⟨false,false,false,true⟩,
   ⟨false,false,true,false⟩,
   ⟨false,false,true,true⟩,
   ⟨true,false,false,false⟩,
   ⟨true,false,false,true⟩,
   ⟨true,false,true,false⟩,
   ⟨true,false,true,true⟩,
   ⟨true,true,false,false⟩,
   ⟨true,true,false,true⟩,
   ⟨true,true,true,false⟩,
   ⟨true,true,true,true⟩]

def branchP3 (s : Int) (k : Nat) (z : Flags) :=
  ∃a b c d : Int,Range s N a b c d ∧ sign (b) (d) (a + d) (b + c)=z ∧
    quadraticP3 s k a b c d
    (sq z.p (b))
    (sq z.q (d))
    (sq z.r (a + d))
    (sq z.t (b + c))

theorem feasibleP3 {a b c d : Int} (u : Range s N a b c d) :
    sign (b) (d) (a + d) (b + c)∈signsP3 := by
  simp [Range,lastX] at u
  by_cases f1 : b<0 <;>
    by_cases f3 : d<0 <;>
    by_cases f5 : a + d<0 <;>
    by_cases f7 : b + c<0 <;>
    first | omega | (simp only [sign,f1,f3,f5,f7,decide_true,decide_false];decide)

theorem reduceP3 (u : System s k N W R E L) :
    ∃z∈signsP3,branchP3 s k z := by
  obtain ⟨a,b,c,d,h,e⟩ := u.raw (by simp [KnownSides,Known,TypeOK,orbit,wind,nxt])
  rw [expandP3] at e
  exact ⟨_,feasibleP3 h,a,b,c,d,h,rfl,by simpa only [sign,signed] using e⟩
#print axioms reduceP3

end Ring65
