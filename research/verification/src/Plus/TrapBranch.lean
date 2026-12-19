import Plus.TrapShape
open Poly Peel
namespace Trap
set_option maxHeartbeats 1800000

inductive Tile where
  | trapezoid (u r : Rat)
  | box (u d : Rat)
  | other (tag : Nat)

/-- Off-path box refinements are a parameter. The necessity argument
    applies to every relation. The converse uses only single leaves. -/
abbrev Boxes := Rat → Rat → Nat → List Tile → Prop
def Single : Boxes := fun u d n xs => n=1 ∧ xs=[.box u d]
def All : Boxes := fun _ _ _ _ => True

/-- Record the surviving trapezoid along either leg. For a base cut,
    triangle, or full Y, retain only its necessary condition. -/
inductive Branch (B : Boxes) (p : Nat) (u : Rat) : Nat → Rat → List Tile → Prop
  | leaf {r} (w : u<r) : Branch B p u 1 r [.trapezoid u r]
  | leg {n i : Nat} {r d xs ys} (w : 0<d) (l : 0<i) (a : p*u*d=3*(i:Rat)) (h : B u d i xs)
      (g : Branch B p u n r ys) : Branch B p u (n+i) (r+d) (xs++ys)
  | base {n r xs} (h : Base p n r) : Branch B p u n r xs
  | tri {n r xs} (h : Triangle p) : Branch B p u n r xs
  | full {n r xs} (h : FullY p n u r) : Branch B p u n r xs

variable {p m n : Nat} {u r s : Rat} {xs ys : List Tile} {B : Boxes}
theorem terminal (hp : IsPrime p) (lp : 11≤p) (w : 3*m<p) (W : Width p m u)
    (f : Branch B p u n r xs) (L : Long p m n r) (N : n≤m) :
    ∃ t, u<t ∧ Long p m 1 t ∧ Tile.trapezoid u t∈xs := by
  induction f with
  | @leaf r h => exact ⟨r,h,L,by simp⟩
  | @leg n i r d xs ys _ _ a _ _ ih =>
    have D : (m:Rat)*d=i := by unfold Width at W;rw [W] at a;grind
    have t : Long p m n r := by
      unfold Long at L ⊢;rw [Rat.natCast_add] at L
      have e := congrArg (fun x : Rat => 2*p*x) D;dsimp only at e;grind
    obtain ⟨q,z,y,b⟩ := ih t (by omega)
    exact ⟨q,z,y,List.mem_append_right _ b⟩
  | base h => exact False.elim ((lemma3 hp lp w N W L).1 h)
  | tri h => exact False.elim (noTriangle hp lp h)
  | full h => exact False.elim ((lemma3 hp lp w N W L).2 h)

def Third (B : Boxes) (p m : Nat) (u : Rat) (ts : List Tile) :=
  Triangle p ∨ ∃ (a b : Nat) (r s : Rat) (xs ys : List Tile),
    0<a ∧ 0<b ∧ a+b=m ∧ u<r ∧ u<s ∧ r+s=1+u ∧
    Long p m a r ∧ Long p m b s ∧ Branch B p u a r xs ∧ Branch B p u b s ys ∧ ts=xs++ys

theorem common {t : Tile} (a : t∈xs) (b : t∈ys) : ¬(xs++ys).Nodup := by
  induction xs with
  | nil => simp at a
  | cons x xs ih =>
    simp only [List.cons_append,List.nodup_cons]
    rcases List.mem_cons.mp a with e|r
    · subst x;exact fun h => h.1 (List.mem_append_right _ b)
    exact fun h => ih r h.2

theorem pair (hp : IsPrime p) (lp : 11≤p) (w : 3*m<p) (W : Width p m u)
    (f : Third B p m u xs) : ¬xs.Nodup ∧ 3*m^2<2*p := by
  rcases f with t|⟨a,b,r,s,l,k,x,y,z,_,_,_,R,S,g,h,rfl⟩
  · exact False.elim (noTriangle hp lp t)
  obtain ⟨t,q,F,e⟩ := terminal hp lp w W g R (by omega)
  obtain ⟨v,_,G,d⟩ := terminal hp lp w W h S (by omega)
  rw [unique (by omega) (by omega) G F] at d
  exact ⟨common e d,(threshold (by omega) (by omega) W F).mp q⟩

theorem theorem2 (hp : IsPrime p) (lp : 11≤p) (w : 3*m<p) (W : Width p m u)
    (perfect : xs.Nodup) : ¬ BoxY p m ∧ ¬ Third B p m u xs :=
  ⟨(inner hp lp w).1,fun h => (pair hp lp w W h).1 perfect⟩
#print axioms theorem2
end Trap
