import Plus.Step68Affine
namespace Cut68
open Tile
set_option maxHeartbeats 900000
variable {i j : Tile} {a b : Bar} {x y : Rat}

theorem middle {a b c d : Rat} (ab : a<b) (cd : c<d) (ad : a<d) (cb : c<b) :
    ∃ u, a<u ∧ u<b ∧ c<u ∧ u<d := by
  let e := if a<c then c else a
  let f := if b<d then b else d
  have h : a≤e ∧ c≤e ∧ f≤b ∧ f≤d ∧ e<f := by unfold e f;split <;> split <;> grind
  have := mid h.2.2.2.2
  exact ⟨(e+f)/2,by grind⟩

theorem commonLevel (q : i.lo<j.hi) (r : j.lo<i.hi) (f : i.Good) (g : j.Good) :
    ∃ u, i.within u ∧ j.within u := by
  obtain ⟨u,s,t,d,e⟩ := middle f.vert g.vert q r
  exact ⟨u,⟨s,t⟩,d,e⟩

def before (i j : Tile) := ∀ y, i.closed y → j.closed y → i.right y≤j.left y

theorem stable (f : i.Good) (g : j.Good) (h : i.apart j)
    (q : i.lo<j.hi) (r : j.lo<i.hi) : before i j ∨ before j i := by
  obtain ⟨u,ci,cj⟩ := commonLevel q r f g
  rcases h u ci cj with p|p
  · exact .inl fun _ d e => ordered f g h ci cj d e p
  exact .inr fun _ d e => ordered g f (fun _ l k => (h _ k l).symm) cj ci d e p

structure Paving (Ω : List Tile) : Prop where
  good : ∀ i∈Ω, i.Good
  disjoint : ∀ i∈Ω, ∀ j∈Ω, i≠j → i.apart j

-- Horizontal intervals from the ambient paving may involve unselected tiles.
-- Coverage of the whole bar is essential. Equality of ordinate alone is weaker.
def Support (Ω : List Tile) (a : Bar) :=
  ∀ x, a.l≤x → x≤a.r → ∃ j∈Ω, (j.lo=a.y ∨ j.hi=a.y) ∧ j.left a.y≤x ∧ x≤j.right a.y
def endpoint (l : List Tile) (a : Bar) := ∃ i∈l, a=i.low ∨ a=i.high

structure Family (l : List Tile) : Prop where
  individual : ∀ i∈l, i.Good
  avoid : ∀ i∈l, ∀ j∈l, i≠j → i.apart j
  bank : ∀ a, endpoint l a → ∀ i∈l, i.within a.y → a.r≤i.left a.y ∨ i.right a.y≤a.l

variable {Ω l : List Tile}
theorem sides (p : Paving Ω) (s : Support Ω a) (m : i∈Ω) (c : i.within a.y) :
    a.r≤i.left a.y ∨ i.right a.y≤a.l ∨ a.r<a.l := by
  have v := (p.good i m).hor
  by_cases t : a.l ≤ a.r
  · by_cases q : a.r≤i.left a.y ∨ i.right a.y≤a.l
    · grind
    have h : ∃ x, a.l≤x ∧ x≤a.r ∧ i.left a.y<x ∧ x<i.right a.y := by
      unfold right at *
      by_cases hs : a.l=a.r
      · exact ⟨a.l,by grind⟩
      obtain ⟨x,j,k,w,z⟩ := middle (a:=a.l) (b:=a.r) (c:=i.left a.y) (d:=i.left a.y+i.w)
        (by grind) (by grind) (by grind) (by grind)
      exact ⟨x,by grind⟩
    obtain ⟨x,o,k,r,d⟩ := h
    obtain ⟨j,n,e,y,z⟩ := s _ o k
    have g := (p.good j n).vert
    unfold within at c
    have h := stable (p.good i m) (p.good j n) (p.disjoint i m j n (by grind))
      (by grind) (by grind)
    have ci : i.closed a.y := by unfold closed;grind
    have cj : j.closed a.y := by unfold closed;grind
    rcases h with h|h
    · have := h _ ci cj;grind
    have := h _ cj ci;grind
  grind

theorem selected (p : Paving Ω) (s : ∀ a, endpoint l a → Support Ω a)
    (sub : ∀ i∈l, i∈Ω) : Family l := by
  refine ⟨fun i m => p.good i (sub i m),
          fun i m j n => p.disjoint i (sub i m) j (sub j n),?_⟩
  intro a e i m c
  have v := sides p (s a e) (sub i m) c
  obtain ⟨j,n,h⟩ := e
  have g := p.good j (sub j n)
  have t : j.containsSide a := by rcases h with rfl|rfl;exact g.bottom;exact g.top
  have := g.hor
  unfold containsSide right at t;grind

theorem compare (p : Family l) (m : i∈l) (n : j∈l) (ne : i≠j)
    (d : i.live x) (e : j.live x) :
    i.right x≤j.left x ∨ j.right x≤i.left x := by
  unfold live at d e
  have h := stable (p.individual i m) (p.individual j n) (p.avoid i m j n ne)
    (by grind) (by grind)
  have a : i.closed x := by unfold closed;grind
  have b : j.closed x := by unfold closed;grind
  exact h.imp (fun u => u x a b) (fun u => u x b a)

theorem sameSide (p : Family l) (m : i∈l) (n : j∈l)
    (d : i.live x) (e : j.live x) (f : i.closed y) (g : j.closed y) :
    i.right x≤j.left x ↔ i.right y≤j.left y := by
  have v := (p.individual i m).hor;have w := (p.individual j n).hor
  by_cases ne : i=j
  · subst i;unfold right;grind
  unfold live at d e
  have h := stable (p.individual i m) (p.individual j n) (p.avoid i m j n ne)
    (by grind) (by grind)
  have a : i.closed x := by unfold closed;grind
  have b : j.closed x := by unfold closed;grind
  rcases h with h|h
  · exact ⟨fun _ => h y f g,fun _ => h x a b⟩
  have u := h x b a;have z := h y g f
  unfold right at *;grind

theorem onBank (p : Family l) (m : i∈l) (n : j∈l) (c : i.within a.y)
    (e : a=j.low ∨ a=j.high) : j.right a.y≤i.left a.y ↔ a.r≤i.left a.y := by
  have t := p.individual j n
  have k : j.containsSide a := by rcases e with rfl|rfl;exact t.bottom;exact t.top
  have v := (p.individual i m).hor;have w := t.hor
  have u := p.bank a ⟨j,n,e⟩ i m c
  unfold containsSide at k;unfold right at *;grind
end Cut68
