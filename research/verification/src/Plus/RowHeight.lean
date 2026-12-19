import Plus.RowLabels
open Poly
namespace Rows35
set_option maxHeartbeats 1600000
variable {p L M D e m r z c h a b n : Nat} {x y : Piece}

theorem parabolic (u : z≤c) (v : c≤h) : 2*z*h+c^2≤2*c*h+z^2 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le u
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le v
  grind

theorem byArea (f : Fits p L x) (w : z≤a*x.c) :
    2*p*z*(a*x.h)≤6*a^2*L^2+p*z^2 := by
  have j := Nat.mul_le_mul_left p (parabolic w
    (Nat.mul_le_mul_left a (Nat.le_of_lt f.height)))
  have l := Nat.mul_le_mul_right (a*x.h)
    (Nat.mul_le_mul_left (2*p) (Nat.mul_le_mul_left a (Nat.le_of_lt f.base)))
  have q := congrArg (fun t => a^2*t) f.area
  grind

def bigCut (e D p m : Nat) (x : Piece) := decide (p^e*(2*m)≤p^D*x.c)
def perRow (p M D m : Nat) := (Q p M D+2*p*m^2)/(4*p*m^2)

theorem stops (hp : IsPrime p) (hm : 0<m) (f : Fits p (p^e*M) x)
    (k : bigCut e D p m x=true) (paid : p^e*(2*m)*n≤p^D*x.h) :
    n≤perRow p M D m := by
  have pp := Nat.lt_trans Nat.zero_lt_one hp.1
  have q := byArea f (of_decide_eq_true k : p^e*(2*m)≤p^D*x.c)
  have t := Nat.le_trans (Nat.mul_le_mul_left (2*p*(p^e*(2*m))) paid) q
  have h : n*(4*p*m^2)*(2*(p^e)^2)≤(Q p M D+2*p*m^2)*(2*(p^e)^2) := by
    unfold Q;grind
  exact (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega : 0<4*p) (Nat.pow_pos hm))).mpr
    (Nat.le_of_mul_le_mul_right h (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos pp))))

/-- A continuous string of pentagons uses the full common branch at each step. -/
def Run : List Piece → Prop
  | [] => True
  | [_] => True
  | t::u::ts => u.h+t.c=t.h ∧ Run (u::ts)

theorem tailRun {xs : List Piece} (h : Run (x::xs)) : Run xs := by
  cases xs with
  | nil => trivial
  | cons y ys => exact h.2

theorem pays {xs : List Piece} (f : ∀ t∈x::xs, Fits p L t) (g : Run (x::xs)) :
    p^e*(2*m)*((x::xs).filter (bigCut e D p m)).length≤p^D*x.h := by
  induction xs generalizing x with
  | nil =>
    rw [List.filter_cons]
    split
    next k =>
      rw [List.filter_nil,List.length_cons,List.length_nil,Nat.mul_one]
      exact Nat.le_trans (of_decide_eq_true k) (Nat.mul_le_mul_left _
        (Nat.le_of_lt (f x List.mem_cons_self).height))
    simp
  | cons y ys ih =>
    rw [List.forall_mem_cons] at f
    have h := ih f.2 (tailRun g)
    rw [←(show y.h+x.c=x.h from g.1),Nat.mul_add (p^D),List.filter_cons]
    split
    next k =>
      rw [List.length_cons,Nat.mul_succ]
      exact Nat.add_le_add h (of_decide_eq_true k)
    exact Nat.le_trans h (Nat.le_add_right _ _)

theorem rowCount (hp : IsPrime p) (hm : 0<m) {xs : List Piece}
    (f : ∀ t∈xs, Fits p (p^e*M) t) (g : Run xs) :
    (xs.filter (bigCut e D p m)).length≤perRow p M D m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases k : bigCut e D p m x=true
    · exact stops hp hm (f x List.mem_cons_self) k (pays f g)
    rw [List.filter_cons,if_neg k]
    exact ih (List.forall_mem_cons.mp f).2 (tailRun g)
end Rows35
