import Plus.StepLawCoordinates
open Poly Peel Gaps05 Density05
namespace Curve05
set_option maxHeartbeats 1700000
variable {A B x y z : Rat} {p s : Nat} {a b c i j d f g : Int}

theorem Tagged.orientAll {R : Node A B} (t : Tagged R (d,f,g)) :
    Tagged R (orient (d,f,g)) := by
  unfold orient
  simp only
  split
  · obtain ⟨l,m,n⟩ := t
    simp only at l m n
    constructor <;> simp only [Int.neg_mul_neg] <;> assumption
  exact t

theorem Sums.tagged (h : Parameters p i j) (l : 0<s) (t : Sums s a b c x y z)
    (u : Normal p i j s a b c) :
    ∃ k ∈ row (p%24) i j, Tagged (t.radicals l u).half k := by
  obtain ⟨d,m⟩ := u.fa
  obtain ⟨f,n⟩ := u.fb
  obtain ⟨g,o⟩ := u.fc
  have r := t.radicals l u
  have e := r.nonzero (smooth h)
  have uv : (x+y)*(x+z)≠0 := fun q => e (by unfold height;rw [q,Rat.zero_mul])
  have v : x+y≠0 := fun q => uv (by rw [q,Rat.zero_mul])
  have w : x+z≠0 := fun q => uv (by rw [q,Rat.mul_zero])
  have yz : y+z≠0 := fun q => e (by unfold height;rw [q,Rat.mul_zero])
  refine ⟨_,u.member h m n o,Tagged.orientAll ⟨?_,?_,?_⟩⟩
  · exact pairLabel l t.first t.second uv m.left n.left
  · change Label (lift x y z+left p i) (d*g)
    rw [r.advance.1]
    exact pairLabel l t.first t.last (prodNZ v yz) m.left o.left
  change Label (lift x y z+right p i j) (f*g)
  rw [r.advance.2]
  exact pairLabel l t.second t.last (prodNZ w yz) n.left o.left

theorem image (h : Parameters p i j) (r : Run (left p i) (right p i j) x y z) :
    ∃ Q : Point (left p i) (right p i j), xread (dbl Q)=x^2 ∧
      ∃ k ∈ row (p%24) i j, Marked Q k := by
  obtain ⟨s,a,b,c,l,n,e⟩ := normalRun h r
  obtain ⟨v,w,g⟩ := recover l e
  obtain ⟨k,m,u⟩ := g.tagged h l n
  exact ⟨_,(g.radicals l n).halfX (smooth h),k,m,.aff u⟩
end Curve05
