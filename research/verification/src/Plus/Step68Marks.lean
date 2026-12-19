import Plus.Step68Distinct
namespace Chain68
open Count68
set_option maxHeartbeats 1800000

structure Shape where
  u : Rat
  v : Rat
  w : Rat
  l : Rat
deriving DecidableEq

namespace Shape
variable {s t : Shape} {A : Rat}
def area (s : Shape) := 2*(s.v*s.w+(s.v+s.w)*s.l)+(s.v-s.u)*(s.v+s.u)
def valid (A : Rat) (s : Shape) :=
  0≤s.u ∧ s.u≤s.v ∧ s.u≤s.w ∧ s.w≤s.l ∧ 0<A ∧ s.area=2*A
theorem pos (p : valid A s) : 0<s.v+s.w := by
  unfold valid area at p
  apply Classical.byContradiction;intro n
  have a : s.v=0 := by grind
  have b : s.u=0 := by grind
  have c : s.w=0 := by grind
  rw [a,b,c] at p;grind

theorem determine (p : valid A s) (q : valid A t)
    (a : s.u=t.u) (b : s.v=t.v) (c : s.w=t.w) : s=t := by
  have k := pos p
  have y : (s.v+s.w)*(s.l-t.l)=0 := by
    have e := p.2.2.2.2.2.trans q.2.2.2.2.2.symm
    unfold area at e
    rw [←a,←b,←c] at e;grind
  have x : s.l=t.l := by
    rcases Rat.mul_eq_zero.mp y with h|h <;> grind
  cases s;cases t;grind

theorem short (p : valid A s) (h : 8*A<1) : s.w+s.v-s.u<1/2 := by
  obtain ⟨u,v,w,l,j,g⟩ := p
  unfold area at g
  have f := Rat.mul_nonneg (show 0≤s.v+s.w by grind) (show 0≤s.l-s.w by grind)
  have t := Rat.mul_nonneg (show 0≤s.u by grind) (show 0≤2*s.v-2*s.u by grind)
  have a := Rat.mul_nonneg (show 0≤s.w by grind) (show 0≤s.w+2*s.v+2*s.u by grind)
  have b : (s.w+s.v-s.u)^2≤2*A := by grind
  apply Classical.byContradiction;intro r
  have e := Rat.mul_nonneg (show 0≤s.w+s.v-s.u-1/2 by grind)
    (show 0≤s.w+s.v-s.u+1/2 by grind)
  grind
end Shape

def rank (l : List Rat) (a : Rat) := (l.filter fun b => decide (b<a)).length
variable {l : List Rat} {a b : Rat}
theorem smaller (x : a∈l) : rank l a<l.length := by
  exact List.length_filter_lt_length_iff_exists.mpr ⟨a,x,by simp⟩
theorem strict (x : a∈l) (j : a<b) : rank l a<rank l b := by
  let f := fun x : Rat => decide (x<a)
  let g := fun x : Rat => decide (x<b)
  have h : (l.filter g).filter f=l.filter f := by
    rw [List.filter_filter]
    have : (fun x => f x && g x)=f := by
      funext x;unfold f g;by_cases y : x<a
      · have w : x<b := by grind
        simp [y,w]
      simp [y]
    rw [this]
  change (l.filter f).length<(l.filter g).length
  rw [←h]
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨a,List.mem_filter.mpr ⟨x,by simp [g,j]⟩,by simp [f]⟩
theorem monotone (x : a∈l) (z : a≤b) : rank l a≤rank l b := by
  by_cases h : a<b
  · exact Nat.le_of_lt (strict x h)
  have : a=b := by grind
  rw [this];exact Nat.le_refl _

theorem inject (x : a∈l) (y : b∈l) (e : rank l a=rank l b) : a=b := by
  by_cases h : a<b
  · have := strict x h;omega
  by_cases k : b<a
  · have := strict y k;omega
  grind
end Chain68
