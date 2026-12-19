import Plus.StepLawLine
namespace Curve05
set_option maxHeartbeats 1300000
variable {A B m n : Rat} {P Q R S : Node A B}

instance nodeEq : DecidableEq (Node A B) := fun a b =>
  if h : a.x=b.x ∧ a.y=b.y then isTrue (Node.equal h.1 h.2)
  else isFalse (fun e => h (by subst b;exact ⟨rfl,rfl⟩))

def angle (P Q : Node A B) :=
  if Q.x=P.x then slope A B P.x P.y else (Q.y-P.y)/(Q.x-P.x)

theorem angleChord (h : Q≠P.neg) : Chord P Q (angle P Q) := by
  unfold angle
  split
  next a =>
    have t := (Node.alternatives a.symm).resolve_right h
    subst Q
    have d : 2*P.y≠0 := by
      intro k
      exact h (Node.equal rfl (by show P.y= -P.y;grind))
    exact ⟨by grind,by rw [show P.y+P.y=2*P.y by grind];unfold slope polar
                       rw [Rat.div_mul_cancel d];grind⟩
  next a => exact regularSecant (fun k => a k.symm) (Rat.div_mul_cancel (by grind))

def hit (P Q : Node A B) (m : Rat) := m^2-A-B-P.x-Q.x

def out (P Q : Node A B) (m : Rat) (l : Chord P Q m) : Node A B :=
  ⟨hit P Q m, -(P.y+m*(hit P Q m-P.x)), l.third rfl rfl⟩

structure Join (P Q R : Node A B) (m : Rat) : Prop where
  chord : Chord P Q m
  abscissa : R.x=m^2-A-B-P.x-Q.x
  ordinate : R.y= -(P.y+m*(R.x-P.x))

namespace Join
theorem make (l : Chord P Q m) : Join P Q (out P Q m l) m := ⟨l,rfl,rfl⟩

theorem swap (h : Join P Q R m) : Join Q P R m := by
  obtain ⟨l,t,z⟩ := h
  have a := l.line
  exact ⟨l.swap,by grind,by grind⟩

theorem undo (h : Join P Q R m) : Join R P.neg Q (-m) := by
  obtain ⟨l,t,z⟩ := h
  have a := l.line
  have b := l.complete t (v:=-R.y) (by grind)
  have c : Chord P.neg R (-m) := by
    constructor <;> simp only [Node.neg] <;> grind
  exact ⟨c.swap,by simp only [Node.neg];grind,by grind⟩

theorem unique (s : Smooth A B) (g : Join P Q R m) (h : Join P Q S n) : R=S := by
  obtain ⟨p,a,b⟩ := g
  obtain ⟨q,c,d⟩ := h
  have := p.unique s q
  exact Node.equal (by grind) (by grind)
end Join
end Curve05
