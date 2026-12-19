import Plus.StepRead
open Poly
namespace Gaps05
set_option maxHeartbeats 1500000
variable {p s t : Nat} {i j a b c d f g : Int}

theorem Factor.divides (h : Factor p i a b d) : (p:Int)∣b := by
  obtain ⟨x,e⟩ := h.right
  exact ⟨_,e.trans (Int.mul_assoc _ _ _)⟩

theorem Normal.image (h : Parameters p i j) (n : Normal p i j s a b c)
    (A : Factor p i a (c-b) d) (B : Factor p (i+j) b (c-a) f)
    (C : Factor p j c (b-a) g) :
    (d,f,g)∈codes (p%24) i j ∧ allowed (p%24) i j (d,f,g)=true := by
  have hp := h.prime
  have lp := h.large
  have k := cover8 A B C (unitLaws hp lp).1 n.parity n.gapA n.gapC
  have r := cover3 A B C n.x3 n.y3 n.z3
  have s := sameSign lp C.divides (B.legendre hp lp) (A.legendre hp lp)
  have t := sameSign lp B.divides (C.legendre hp lp) (A.legendre hp lp)
  exact ⟨k,by simp only [allowed,s,t,r,beq_self_eq_true,Bool.true_and]⟩

theorem kept {t : Code} {xs : List Code} (h : t∈xs) : t∈xs.eraseDups := by
  suffices ∀ us vs : List Code, t∈us ∨ t∈vs → t ∈ List.eraseDupsBy.loop (· == ·) us vs from
    this xs [] (.inl h)
  intro us
  induction us with
  | nil => simp [List.eraseDupsBy.loop]
  | cons x us ih =>
    intro vs z
    rw [List.eraseDupsBy.loop]
    split
    · rename_i g
      obtain ⟨w,m,k⟩ := List.any_eq_true.mp g
      have : x=w := beq_iff_eq.mp k
      apply ih
      simp only [List.mem_cons] at z
      grind
    apply ih
    simp only [List.mem_cons] at z ⊢
    grind

theorem Normal.member (h : Parameters p i j) (n : Normal p i j s a b c)
    (A : Factor p i a (c-b) d) (B : Factor p (i+j) b (c-a) f)
    (C : Factor p j c (b-a) g) :
    orient (d,f,g) ∈ row (p%24) i j := by
  have y := n.image h A B C
  exact kept (List.mem_map.mpr ⟨_,List.mem_filter.mpr y,rfl⟩)

/-- For identical signed classes, the three pairwise products are squares.
Their differences have exactly the same weights with half the denominator. -/
theorem step (n : Normal p i j s a b c) (l : 0<s)
    (A : Factor p i a (c-b) d) (B : Factor p (i+j) b (c-a) d)
    (C : Factor p j c (b-a) d) : Trial p i j s := by
  obtain ⟨u,e⟩ := A.left
  obtain ⟨v,q⟩ := B.left
  obtain ⟨w,r⟩ := C.left
  have x : (d*u*v)^2=a*b := by rw [e,q];grind
  have y : (d*u*w)^2=a*c := by rw [e,r];grind
  have z : (d*v*w)^2=b*c := by rw [q,r];grind
  exact ⟨l,d*u*v,d*u*w,d*v*w,by rw [y,x,←n.gapA];grind,by rw [z,y,←n.gapC];grind⟩

theorem impossible (h : Parameters p i j) (cell : small (p%24) i j=true) :
    ¬∃ t, Trial p i j t := by
  intro trial
  obtain ⟨t,⟨lt,x,y,z,e⟩,r⟩ := Zig.minimum trial
  obtain ⟨s,rfl⟩ := even (unitLaws h.prime h.large).1 e h.il h.ir h.jl h.jr
  obtain ⟨v,w,q,m,k⟩ := align h.prime e
  obtain ⟨a,b,c,n⟩ := normalize h ⟨lt,r⟩ q m k
  obtain ⟨d,A⟩ := n.fa
  obtain ⟨f,B⟩ := n.fb
  obtain ⟨g,C⟩ := n.fc
  have u := n.image h A B C
  obtain ⟨rfl,rfl⟩ := cutDown (residue h.prime h.large) h.pair cell u.1 u.2
  exact r s (by omega) (step n (by omega) A B C)
end Gaps05
