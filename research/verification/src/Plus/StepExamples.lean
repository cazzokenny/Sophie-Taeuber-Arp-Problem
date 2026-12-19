import Plus.StepBuild
open Poly
namespace Guill05
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem primeTest (p : Nat) (h : 1<p)
    (t : (List.range p).all (fun k => decide (k≤1 ∨ p%k≠0))=true) : IsPrime p := by
  refine ⟨h,?_⟩
  intro k l u
  have := List.all_eq_true.mp t k (List.mem_range.mpr u)
  simp at this;omega
theorem prime11 : IsPrime 11 := primeTest _ (by decide) (by decide +kernel)
theorem prime13 : IsPrime 13 := primeTest _ (by decide) (by decide +kernel)
theorem prime17 : IsPrime 17 := primeTest _ (by decide) (by decide +kernel)
theorem prime23 : IsPrime 23 := primeTest _ (by decide) (by decide +kernel)
theorem prime47 : IsPrime 47 := primeTest _ (by decide) (by decide +kernel)
theorem prime73 : IsPrime 73 := primeTest _ (by decide) (by decide +kernel)

theorem witness11 : Has 11 4 := by
  have h : Recipe 11 2 1 (4077699599/(303197960*11)) (5363046001/(303197960*11)) (5901658801/(303197960*11)) := by
    constructor <;> decide +kernel
  exact construct (by decide) (by decide) (by decide) (by decide) (by decide) h

theorem witness13 : Fits 13 3 := by
  have h : Recipe 13 1 1 (140788040641/(18397651020*13)) (214993512241/(18397651020*13)) (269486823841/(18397651020*13)) := by
    constructor <;> decide +kernel
  exact constructIn (by decide) (by decide) (by decide) (by decide) (by decide) h (by decide +kernel)

theorem witness17 : Fits 17 3 := by
  have h : Recipe 17 1 1 (32622738470401/(2183123250140*17)) (39374837550001/(2183123250140*17)) (45127736469601/(2183123250140*17)) := by
    constructor <;> decide +kernel
  exact constructIn (by decide) (by decide) (by decide) (by decide) (by decide) h (by decide +kernel)

theorem witness23 : Fits 23 3 := by
  have h : Recipe 23 1 1 (71039317441/(7577648680*23)) (113888759041/(7577648680*23)) (144550040641/(7577648680*23)) := by
    constructor <;> decide +kernel
  exact constructIn (by decide) (by decide) (by decide) (by decide) (by decide) h (by decide +kernel)

theorem witness47 : Fits 47 4 := by
  have h : Recipe 47 1 2 (1103/(20*47)) (1153/(20*47)) (1247/(20*47)) := by
    constructor <;> decide +kernel
  exact constructIn (by decide) (by decide) (by decide) (by decide) (by decide) h (by decide +kernel)

theorem witness73 : Fits 73 3 := by
  have h : Recipe 73 1 1 (147320448682559/(1834898123240*73)) (152243211315841/(1834898123240*73)) (157011707154241/(1834898123240*73)) := by
    constructor <;> decide +kernel
  exact constructIn (by decide) (by decide) (by decide) (by decide) (by decide) h (by decide +kernel)

theorem minimum11 : Minimum (Has 11) 4 :=
  ⟨witness11,fun _ => residueFour prime11 (by decide) (by decide)⟩

theorem nowhere11 (n : Nat) : ¬Fits 11 n := by
  intro f
  have := capacity prime11 (by decide) f
  have := minimum11.2 _ f.has
  omega

theorem exactThree {p : Nat} (h : IsPrime p) (lp : 11≤p) (f : Fits p 3) :
    Minimum (Has p) 3 ∧ Minimum (Fits p) 3 :=
  ⟨⟨f.has,fun _ => lower h lp⟩,⟨f,fun _ g => lower h lp g.has⟩⟩

theorem examples :
    (Minimum (Has 11) 4 ∧ ∀ n, ¬Fits 11 n) ∧
    (Minimum (Has 13) 3 ∧ Minimum (Fits 13) 3) ∧
    (Minimum (Has 17) 3 ∧ Minimum (Fits 17) 3) :=
  ⟨⟨minimum11,nowhere11⟩,exactThree prime13 (by decide) witness13,exactThree prime17 (by decide) witness17⟩

theorem twoMore : Minimum (Has 23) 3 ∧ Minimum (Has 73) 3 :=
  ⟨(exactThree prime23 (by decide) witness23).1,(exactThree prime73 (by decide) witness73).1⟩
#print axioms examples
end Guill05
