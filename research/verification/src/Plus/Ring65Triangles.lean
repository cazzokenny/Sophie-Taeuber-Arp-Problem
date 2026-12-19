import Plus.Ring65Square
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}


open Shape

def squareList : List (Shape × Flags) :=
  [(P1,⟨false,false,false,false⟩),
   (P1,⟨false,true,false,false⟩),
   (P1,⟨true,true,true,false⟩),
   (P1,⟨true,true,true,true⟩),
   (P2,⟨true,true,false,false⟩),
   (P2,⟨true,true,false,true⟩),
   (P2,⟨true,true,true,true⟩),
   (T1,⟨false,false,false,false⟩),
   (T1,⟨false,true,false,false⟩),
   (T1,⟨false,true,true,false⟩),
   (T1,⟨true,true,true,false⟩),
   (T2,⟨true,true,false,false⟩),
   (T2,⟨true,true,true,false⟩)]

theorem squareCases {t : Shape} {z : Flags} {a b c d : Int}
    (u : Narrow04.Index k) (p : 0<s) (h : equations k t z s a b c d)
    (m : (t,z)∈squareList) : False := by
  simp only [squareList,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [equations,quadraticP1] at h
    apply squareTop (x₀:=-a - d + s) u p h
    simp [sq] <;> grind
  · simp only [equations,quadraticP1] at h
    apply squareTop (x₀:=-a - d + s) u p h
    simp [sq] <;> grind
  · simp only [equations,quadraticP1] at h
    apply squareBottom (x₀:=b + c + s) u p h
    simp [sq] <;> grind
  · simp only [equations,quadraticP1] at h
    apply squareBottom (x₀:=b + c + s) u p h
    simp [sq] <;> grind
  · simp only [equations,quadraticP2] at h
    apply squareBottom (x₀:=b + c + s) u p h
    simp [sq] <;> grind
  · simp only [equations,quadraticP2] at h
    apply squareBottom (x₀:=b + c + s) u p h
    simp [sq] <;> grind
  · simp only [equations,quadraticP2] at h
    apply squareBottom (x₀:=b + c + s) u p h
    simp [sq] <;> grind
  · simp only [equations,quadraticT1] at h
    apply squareTop (x₀:=-a - d + s) u p h
    simp [sq] <;> grind
  · simp only [equations,quadraticT1] at h
    apply squareTop (x₀:=-a - d + s) u p h
    simp [sq] <;> grind
  · simp only [equations,quadraticT1] at h
    apply squareRight (x₀:=-c + s) u p h
    simp [sq] <;> grind
  · simp only [equations,quadraticT1] at h
    apply squareRight (x₀:=-c + s) u p h
    simp [sq] <;> grind
  · simp only [equations,quadraticT2] at h
    apply squareRight (x₀:=-c + s) u p h
    simp [sq] <;> grind
  · simp only [equations,quadraticT2] at h
    apply squareRight (x₀:=-c + s) u p h
    simp [sq] <;> grind


def residualList (k : Nat) :=
  (remaining k).filter (fun x => decide (x∉squareList))

theorem survivors (u : Narrow04.Index k) :
    (residualList k).length=if k=13 then 65 else 64 := by
  rcases u with rfl|rfl|rfl|rfl <;> decide +kernel

theorem residualVolume : volume residualList=170159 := by
  obtain ⟨a,b,c,d⟩ := weightCount
  simp only [volume,batches,a,b,c,d,survivors (show Narrow04.Index 10 from .inl rfl),
    survivors (show Narrow04.Index 11 from .inr (.inl rfl)),
    survivors (show Narrow04.Index 13 from .inr (.inr (.inl rfl))),
    survivors (show Narrow04.Index 17 from .inr (.inr (.inr rfl)))]
  decide
#print axioms squareCases
#print axioms survivors
#print axioms residualVolume
end Ring65
