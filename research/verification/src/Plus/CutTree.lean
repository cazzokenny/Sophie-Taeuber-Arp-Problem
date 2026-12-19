import Plus.Twins
open Poly Peel
namespace Exact
/-! Guillotine dissections of parallelograms. The swap constructor
also allows cuts in the second direction at any internal vertex. -/
inductive Tree (A : Rat) : Rat → Rat → List Key → Prop
  | leaf {w h} (pw : 0<w) (ph : 0<h) (a : w*h=A) : Tree A w h [shape w h 0]
  | stack {w y z xs ys} : Tree A w y xs → Tree A w z ys → Tree A w (y+z) (xs++ys)
  | swap {w h xs} : Tree A w h xs → Tree A h w xs

def shorter (xs : List Key) := ∃ ys : List Key, ys.length+1=xs.length ∧ ∀ t, t∈xs ↔ t∈ys
variable {A w h : Rat} {xs ys : List Key}
theorem Tree.pos (f : Tree A w h xs) : 0<w ∧ 0<h := by
  induction f <;> grind
theorem Tree.reduction (f : Tree A w h xs) : (xs=[shape w h 0] ∧ w*h=A) ∨ shorter xs := by
  induction f with
  | leaf _ _ a => exact .inl ⟨rfl,a⟩
  | @swap w h xs _ ih =>
    rw [show shape h w 0=shape w h 0 by simp only [shape,Prod.mk.injEq];grind,Rat.mul_comm];exact ih
  | @stack w y z xs ys f g a b =>
    right
    rcases a with ⟨rfl,p⟩|⟨l,u,v⟩
    · rcases b with ⟨rfl,q⟩|⟨l,u,v⟩
      · have e : y=z := canc f.pos.1 (by grind)
        subst z;exact ⟨[shape w y 0],by simp,by simp⟩
      · exact ⟨shape w y 0::l,by simp;omega,by intro t;simp [v]⟩
    · exact ⟨l++ys,by simp;omega,by intro t;simp [v]⟩

theorem Tree.forced (f : Tree A w h xs) (l : 2≤xs.length) : shorter xs := by
  rcases f.reduction with ⟨rfl,_⟩|e
  · simp at l
  exact e

theorem twoLosses {w' h' : Rat} (f : Tree A w h xs) (g : Tree A w' h' ys)
    (l : 2≤xs.length) (r : 2≤ys.length) (zs : List Key) :
    ∃ ts : List Key, ts.length+2=(zs++(xs++ys)).length ∧
      ∀ t, t∈zs++(xs++ys) ↔ t∈ts := by
  obtain ⟨u,p,e⟩ := f.forced l
  obtain ⟨v,q,k⟩ := g.forced r
  exact ⟨zs++(u++v),by simp;omega,by intro t;simp [e,k]⟩

theorem stair {U : Nat → Rat} {m : Nat} (p : 0<A) (h : Progress U A 0 (m+1))
    (i : Nat) (l : 2≤i) (r : i≤m) :
    Tree A (U i) (U (i+1)) ((descending U 1 (i-1)).map (bar A)++[bar A (U 2)]) := by
  suffices e : ∀ n, n+2≤m → Tree A (U (n+2)) (U (n+2+1))
      ((descending U 1 (n+1)).map (bar A)++[bar A (U 2)]) by
    have t := e (i-2) (by omega)
    rwa [show i-2+2=i by omega,show i-2+1=i-1 by omega] at t
  intro n b
  induction n with
  | zero =>
    have w := h.pos 2 (by omega) (by omega)
    have v := h.product 2 (by omega) (by omega)
    have y : 0<A/U 2 := by rw [Rat.div_def];exact Rat.mul_pos p (Rat.inv_pos.mpr w)
    have z : U 2 * (A/U 2)=A := by rw [Rat.mul_comm,Rat.div_mul_cancel (by grind)]
    have eq : U 3=A/U 2 + A/U 2 := canc w (by simp at v;grind)
    have t : Tree A (U 2) (A/U 2) [bar A (U 2)] := .leaf w y z
    change Tree A (U 2) (U 3) _
    rw [eq];exact .stack t t
  | succ n ih =>
    have t := ih (by omega)
    have w := h.pos (n+2+1) (by omega) (by omega)
    have z : U (n+2+1)*(A/U (n+2+1))=A := by rw [Rat.mul_comm,Rat.div_mul_cancel (by grind)]
    have u : Tree A (U (n+2+1)) (A/U (n+2+1)) [bar A (U (n+2+1))] :=
      .leaf w (by rw [Rat.div_def];exact Rat.mul_pos p (Rat.inv_pos.mpr w)) z
    have v := h.product (n+2) (by omega) (by omega)
    have y := h.product (n+2+1) (by omega) (by omega)
    rw [cast1] at y
    have eq : U (n+2+1+1)=A/U (n+2+1)+U (n+2) := canc w (by grind)
    rw [show n+1+2=n+2+1 by omega,eq,descending,List.map_cons,List.cons_append,
      show 1+(n+1)+1=n+2+1 by omega]
    exact .stack u t.swap

namespace Data
variable {N m r : Nat} (d : Data N m r)
theorem tree (f : Bool) : Tree d.A 1 d.W (d.twin f) := by
  have w := d.nmin
  have t := stair d.pa (d.xLaw f) m (by omega) (by omega)
  have a := d.uTop;have b := d.uStart
  have u : d.X f m=if f then 1 else d.W := by cases f <;> simp [X,v,b]
  have o : d.X f (m+1)=if f then d.W else 1 := by
    have z : (m+1)%2 ≠ m%2 := by omega
    cases f <;> simp [X,v,a,z]
  rw [u,o] at t
  cases f
  · exact t.swap
  · exact t
#print axioms tree
#print axioms twoLosses
end Data
end Exact
