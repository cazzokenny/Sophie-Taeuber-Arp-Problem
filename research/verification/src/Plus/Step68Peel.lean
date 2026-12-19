import Std
namespace Chain68
set_option maxHeartbeats 1200000
/-- Deletion data for a subcubic 120-degree graph. The last two inputs to
    rim count the outer vertices and the surviving missing arms. -/
inductive Peel : Nat → Nat → Prop where
  | empty : Peel 0 0
  | isolated : Peel 1 3
  | split {u v b d} : Peel u b → Peel v d → Peel (u+v) (b+d)
  | bridge {u v b d} : 0<u → 0<v → Peel u b → Peel v d → Peel (u+v) (b+d-2)
  | rim {v b c d} : Peel v d → 6≤b → c≤2*b-6 → d≤b-6 → Peel (v+c) b

variable {u v b d p t y f : Nat}
theorem combine (l : 3≤b) (r : 3≤d) (h : 7≤b+d) :
    b^2+d^2≤(b+d-2)^2 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le r
  rw [show 3+i+(3+j)-2=4+i+j by omega,
    show (4+i+j)^2=(3+i)^2+(3+j)^2-2+2*(i+j)+2*i*j by
      have a : 2≤(3+i)^2+(3+j)^2 := by grind
      have w : 2+(4+i+j)^2=(3+i)^2+(3+j)^2+2*(i+j)+2*i*j := by grind
      omega]
  omega

theorem isoperimetric (e : Peel v b) : 6*v≤b^2 ∧ (0<v → 3≤b) := by
  induction e with
  | empty => decide
  | isolated => decide
  | @split u v b d _ _ i j =>
    have w : (b+d)^2=b^2+d^2+2*b*d := by grind
    obtain ⟨i,h⟩ := i;obtain ⟨j,k⟩ := j
    omega
  | @bridge u v b d h k _ _ i j =>
    have l := i.2 h;have r := j.2 k;have g := i.1;have z := j.1
    refine ⟨?_,by omega⟩
    by_cases q : 7≤b+d
    · have := combine l r q;omega
    have e : b=3 := by omega
    have a : d=3 := by omega
    subst b d;omega
  | @rim v b c d _ w a g i =>
    have z := Nat.pow_le_pow_left g 2
    have y : (b-6)^2+6*(2*b-6)=b^2 := by
      obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le w
      rw [show 2*(6+x)-6=6+2*x by omega,show 6+x-6=x by omega];grind
    have := i.1
    omega

theorem acute (r : Peel y b) (h : b≤t) (e : y+t+2=2*p) (a : t≤2*f) :
    12*p≤(t+3)^2+3 ∧ 12*p≤(2*f+3)^2+3 := by
  have w := (isoperimetric r).1
  have g := Nat.pow_le_pow_left h 2
  have z : (t+3)^2=t^2+6*t+9 := by grind
  have := Nat.pow_le_pow_left (Nat.add_le_add_right a 3) 2
  omega

theorem leastArms {m : Nat} (r : Peel y b) (h : b≤t) (e : y+t+2=2*p) (a : t≤2*f)
    (min : ∀ i, 12*p≤(i+3)^2+3 → m≤i) : (m+1)/2≤f := by
  have := min _ (acute r h e a).2;omega
end Chain68
