import Plus.Work69Squares
import Plus.Work69SweepP1
import Plus.Work69SweepP2
import Plus.Work69SweepP3
import Plus.Work69SweepT1
import Plus.Work69SweepT2
import Plus.Work69SweepT3
import Plus.Work69SweepT4
import Plus.Work69SweepT5
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Ring65
namespace Crown69
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

open Shape Gate66

theorem triangleRow {t : Shape} {mask : Flags} (m : (t,mask)∈squareList) :
    ClearRow t mask := by
  intro w l g
  obtain ⟨s,a,b,c,d,r,h⟩ := g
  have p := (heightBounds r).1
  have z := (maxFive l).2
  simp only [squareList,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · apply noSquare (x:=-a - d + s) p z.2.2.2.1 h.2.2.2.1
    simp [evaluateFive,sq] <;> grind
  · apply noSquare (x:=-a - d + s) p z.2.2.2.1 h.2.2.2.1
    simp [evaluateFive,sq] <;> grind
  · apply noSquare (x:=b + c + s) p z.2.1 h.2.1
    simp [evaluateFive,sq] <;> grind
  · apply noSquare (x:=b + c + s) p z.2.1 h.2.1
    simp [evaluateFive,sq] <;> grind
  · apply noSquare (x:=b + c + s) p z.2.1 h.2.1
    simp [evaluateFive,sq] <;> grind
  · apply noSquare (x:=b + c + s) p z.2.1 h.2.1
    simp [evaluateFive,sq] <;> grind
  · apply noSquare (x:=b + c + s) p z.2.1 h.2.1
    simp [evaluateFive,sq] <;> grind
  · apply noSquare (x:=-a - d + s) p z.2.2.2.1 h.2.2.2.1
    simp [evaluateFive,sq] <;> grind
  · apply noSquare (x:=-a - d + s) p z.2.2.2.1 h.2.2.2.1
    simp [evaluateFive,sq] <;> grind
  · apply noSquare (x:=-c + s) p z.2.2.1 h.2.2.1
    simp [evaluateFive,sq] <;> grind
  · apply noSquare (x:=-c + s) p z.2.2.1 h.2.2.1
    simp [evaluateFive,sq] <;> grind
  · apply noSquare (x:=-c + s) p z.2.2.1 h.2.2.1
    simp [evaluateFive,sq] <;> grind
  · apply noSquare (x:=-c + s) p z.2.2.1 h.2.2.1
    simp [evaluateFive,sq] <;> grind

theorem coverRegistry : registry.filter (fun q => decide (q∉squareList))=
    rowsP1 ++ rowsP2 ++ rowsP3 ++ rowsT1 ++ rowsT2 ++ rowsT3 ++ rowsT4 ++ rowsT5 := by decide +kernel

theorem checkedAll : Done registry := by
  rintro ⟨t,z⟩ m
  by_cases f : (t,z)∈squareList
  · exact triangleRow f
  have x : (t,z)∈registry.filter (fun q => decide (q∉squareList)) := List.mem_filter.mpr ⟨m,decide_eq_true f⟩
  rw [coverRegistry] at x
  simp only [List.mem_append] at x
  rcases x with ((((((u|u)|u)|u)|u)|u)|u)|u
  · exact checkedP1 _ u
  · exact checkedP2 _ u
  · exact checkedP3 _ u
  · exact checkedT1 _ u
  · exact checkedT2 _ u
  · exact checkedT3 _ u
  · exact checkedT4 _ u
  · exact checkedT5 _ u

#print axioms checkedAll

end Crown69
