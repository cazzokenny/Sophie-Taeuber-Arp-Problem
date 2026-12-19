import Plus.SplitCorner
open Contact Rect
namespace Split20
set_option maxHeartbeats 2500000
variable {x y z a b c S t w h : Rat} {xs ys : List Box} {n m : Nat}

/-- Two consecutive cuts go in different directions. The last
rectangle is distinguished from its predecessor by its larger area. -/
theorem Column.distinct (v : Column a b n x y xs) (lb : 0<b) :
    xs.Pairwise (fun e d => e.w≠d.w ∨ e.h≠d.h) := by
  induction v with
  | cap => simp
  | @cut x y z n xs p q f g ih =>
    rw [List.pairwise_cons]
    constructor
    · intro d m
      obtain ⟨u,t,rfl⟩ := List.mem_map.mp m
      obtain ⟨o,h,r⟩ := g.boxes.2 _ t
      by_cases j : 2≤n
      · left
        have := r j
        change x-0≠u.h;grind
      have l := g.pos
      obtain ⟨e,v,l1,l2,w⟩ := g.tip
      have en : e=u := by
        have z := g.boxes.1
        cases xs with
        | nil => simp at v
        | cons i is =>
          have : is=[] := List.length_eq_zero_iff.mp (by simp at z;omega)
          subst is;simp at t v;grind
      subst e
      change x-0≠u.h ∨ y-z≠u.w;grind
    rw [List.pairwise_map]
    exact ih.imp (fun {u v} h => by change u.h≠v.h ∨ u.w≠v.w;grind)

/-- Coordinates t for which no rectangle straddles t. Exterior
coordinates are permitted in the predicate and excluded by the lemmas. -/
def vert (xs : List Box) (t : Rat) := ∀ e∈xs,e.r≤t ∨ t≤e.l
def horiz (xs : List Box) (t : Rat) := ∀ e∈xs,e.t≤t ∨ t≤e.b

theorem Column.noVertical (v : Column a b n x y xs) (g : vert xs t) :
    t≤0 ∨ x≤t := by
  cases v with
  | cap => exact Or.symm (g _ List.mem_cons_self)
  | cut => exact Or.symm (g _ List.mem_cons_self)

theorem Column.horizontal (v : Column a b n x y xs) (a2 : 2≤n) (l : 0<t) (h : t<y) :
    horiz xs t ↔ ∃ z,t=z ∧ x*(y-z)=a := by
  cases v with
  | cap => omega
  | @cut x y z n xs p q f g =>
    constructor
    · intro m
      have w := m _ List.mem_cons_self
      have k := g.noVertical (t:=t) (fun e u => m e.flip (List.mem_cons_of_mem _ (List.mem_map_of_mem u)))
      exact ⟨z,by dsimp at w;grind,f⟩
    rintro ⟨u,rfl,k⟩ e r
    have i : t=z := Peel.canc p (by grind)
    rcases List.mem_cons.mp r with rfl|r
    · exact .inr (by dsimp;grind)
    obtain ⟨d,j,rfl⟩ := List.mem_map.mp r
    have w := (g.boxes.2 d j).1
    unfold inside at w
    left;change d.r≤t;grind
end Split20
