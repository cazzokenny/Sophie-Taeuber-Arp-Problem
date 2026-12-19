import Plus.StepLawAverage
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1450000
variable {q : Nat} {a b : Int}

theorem plusSigma (q : Nat) (f g : Int → Int) :
    sigma q (fun x => f x+g x)=sigma q f+sigma q g := by
  simpa using linear q f g 1

theorem switch (q : Nat) (f : Int → Int → Int) :
    sigma q (fun x => sigma q (f x))=sigma q (fun y => sigma q (fun x => f x y)) := by
  suffices ∀ L, total L (fun x => sigma q (f x))=sigma q (fun y => total L (fun x => f x y))
    from this (reps q)
  intro L
  induction L with
  | nil => simp [total,zeroMass]
  | cons x L ih =>
    simp only [total,List.map_cons,List.sum_cons,plusSigma] at ih ⊢
    rw [ih]

theorem constantSum (q : Nat) (a : Int) : sigma q (fun _ => a)=q*a := by
  suffices ∀ L, total L (fun _ => a)=L.length*a by
    simpa only [sigma,repsLength] using this (reps q)
  intro L
  induction L with
  | nil => simp [total]
  | cons x L ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one] at ih ⊢
    rw [ih];grind

def spike (q : Nat) (x : Int) : Int := if (q:Int)∣x then 1 else 0

theorem spikeSum (h : IsPrime q) : sigma q (spike q)=1 := by
  have g (xs : List Int) (e : ∀ x∈xs,¬(q:Int)∣x) : total xs (spike q)=0 := by
    have z := List.map_congr_left (l:=xs) (f:=spike q) (g:=fun _ => (0:Int))
      (fun x a => if_neg (e x a))
    rw [total,z]
    clear e z
    induction xs <;> simp_all
  have pos := h.1
  have t (xs : List Int) (v : xs.Nodup) (r : ∀ x∈xs,x∈reps q) (w : 0∈xs) :
      total xs (spike q)=1 := by
    induction xs with
    | nil => simp at w
    | cons x xs ih =>
      have k := List.nodup_cons.mp v
      have u := r _ List.mem_cons_self
      have d := fun y h => r y (List.mem_cons_of_mem x h)
      have m (y : Int) (e : y∈reps q) (b : (q:Int)∣y) : y=0 :=
        repsEq e (repsMem.mpr (by omega)) (by simpa using b)
      change spike q x+total xs (spike q)=1
      by_cases l : x=0
      · subst x
        rw [g _ (fun y e b => k.1 ((m _ (d _ e) b) ▸ e))]
        simp [spike]
      rw [ih k.2 d ((List.mem_cons.mp w).resolve_left (Ne.symm l)),spike,
        if_neg (fun b => l (m _ u b))];decide
  exact t _ (uniqueReps q) (fun _ e => e) (repsMem.mpr (by omega))

def corr (q : Nat) (a b : Int) := sigma q (fun x => chi q (x+a)*chi q (x+b))

theorem corrSame (h : IsPrime q) (l : 2<q) (u : ¬(q:Int)∣b-a) :
    corr q a b=corr q 0 1 := by
  let f (x : Int) := chi q (x+a)*chi q (x+b)
  have changeVar := affineSum h u (-a) f (by
    intro x y e;unfold f
    rw [chiCongr h l (a:=x+a) (b:=y+a) (Zig.viaD e (by grind)),
      chiCongr h l (a:=x+b) (b:=y+b) (Zig.viaD e (by grind))])
  apply Eq.trans changeVar.symm
  apply totals
  intro x
  unfold f
  rw [show (b-a)*x+ -a+a=(b-a)*x by grind,
    show (b-a)*x+ -a+b=(b-a)*(x+1) by grind,chiMul h l,chiMul h l]
  have := chiSq u
  grind
end Local05
