import Plus.Step68Closed
namespace Cut68
open Tile
set_option maxHeartbeats 1400000

-- A coordinate is queried only against rational boundaries. Any real point X
-- supplies lower(q) := q ≤ X and upper(q) := X ≤ q.
structure Point where
  lower : Rat → Prop
  upper : Rat → Prop
  total : ∀ r, lower r ∨ upper r
  chain : ∀ r s, lower r → upper s → r≤s
  down : ∀ r s, r≤s → lower s → lower r
  up : ∀ r s, r≤s → upper r → upper s
def Point.inSeg (x : Point) (a b : Rat) := x.lower a ∧ x.upper b
def Point.inside (x : Point) (a b : Rat) := ¬x.upper a ∧ ¬x.lower b
def rational (q : Rat) : Point :=
  ⟨fun r => r≤q,fun r => q≤r,fun _ => Rat.le_total,fun _ _ => Rat.le_trans,
    fun _ _ => Rat.le_trans,fun _ _ h t => Rat.le_trans t h⟩

theorem sample (x : Point) (l : List Rat) {a b : Rat} (d : x.inSeg a b) :
    ∃ t, (a≤t ∧ t≤b) ∧ (∀ u∈l, u≤t → x.lower u) ∧ (∀ v∈l, t≤v → x.upper v) := by
  let s := a::b::l
  obtain ⟨u,mu,hu,f⟩ := chooseMin (l:=s) (p:=x.lower) (fun v => -v) ⟨a,by simp [s],d.1⟩
  obtain ⟨v,mv,hv,g⟩ := chooseMin (l:=s) (p:=x.upper) (fun v => v) ⟨b,by simp [s],d.2⟩
  have k := x.chain u v hu hv
  have h := f a (by simp [s]) d.1
  have j := g b (by simp [s]) d.2
  have t : ∃ q, (a≤q ∧ q≤b) ∧ (v≤q → q=u) ∧ (q≤u → q=v) := by
    by_cases w : u=v
    · exact ⟨u,by grind⟩
    have := mid (x:=u) (y:=v) (by grind)
    exact ⟨(u+v)/2,by grind⟩
  obtain ⟨q,r,z,w⟩ := t
  refine ⟨q,r,?_,?_⟩
  · intro i m lte
    rcases x.total i with h|h
    · exact h
    have := g i (by simp [s,m]) h
    exact x.down i u (by grind) hu
  intro i m lte
  rcases x.total i with h|h
  · have := f i (by simp [s,m]) h
    exact x.up v i (by grind) hv
  exact h

def xSides (l : List Tile) (i : Tile) := [place l i,place l i+i.w]
def ySides (i : Tile) := [i.lo,i.hi]

variable {l : List Tile} {a b : Bar} {x y : Point} {i j : Tile}
theorem coverPoint (p : Network l a b) (nd : l.Nodup) (ne : l≠[])
    (h : x.inSeg 0 (flux l a)) (g : y.inSeg a.y b.y) :
    ∃ i∈l, x.inSeg (place l i) (place l i+i.w) ∧ y.inSeg i.lo i.hi := by
  obtain ⟨u,d,f,k⟩ := sample x (l.flatMap (xSides l)) h
  obtain ⟨v,e,t,z⟩ := sample y (l.flatMap ySides) g
  obtain ⟨i,m,⟨u₁,u₂⟩,v₁,v₂⟩ := fullCover p nd ne e d
  exact ⟨i,m,⟨f _ (List.mem_flatMap.mpr ⟨i,m,by simp [xSides]⟩) v₁,
    k _ (List.mem_flatMap.mpr ⟨i,m,by simp [xSides]⟩) v₂⟩,
    t _ (List.mem_flatMap.mpr ⟨i,m,by simp [ySides]⟩) u₁,
    z _ (List.mem_flatMap.mpr ⟨i,m,by simp [ySides]⟩) u₂⟩

theorem cross {a b c d : Rat} (s : x.inside a b) (t : x.inside c d) : a<d := by
  by_cases e : d≤a
  · have := x.down d a e ((x.total a).resolve_right s.1)
    exact False.elim (t.2 this)
  grind

theorem ordering (p : Network l a b) (m : i∈l) (n : j∈l)
    (d : y.inside i.lo i.hi) (e : y.inside j.lo j.hi) :
    before i j ↔ place l i+i.w≤place l j := by
  obtain ⟨u,t,v⟩ := commonLevel (cross d e) (cross e d) (p.individual i m) (p.individual j n)
  have f : i.live u := by unfold within at t;unfold live;grind
  have g : j.live u := by unfold within at v;unfold live;grind
  rw [←orderIff p m n f g]
  refine ⟨fun h => h u (closeOfWithin t) (closeOfWithin v),?_⟩
  intro h r a b
  exact (sameSide p.toFamily m n f g a b).mp h

theorem strictSplit (p : Network l a b) (m : i∈l) (n : j∈l) (ne : i≠j)
    (d : y.inside i.lo i.hi) (e : y.inside j.lo j.hi) :
    place l i+i.w≤place l j ∨ place l j+j.w≤place l i := by
  rw [←ordering p m n d e,←ordering p n m e d]
  exact stable (p.individual i m) (p.individual j n) (p.avoid i m j n ne) (cross d e) (cross e d)

theorem uniquePoint (p : Network l a b) (m : i∈l) (n : j∈l)
    (h : x.inside (place l i) (place l i+i.w)) (k : x.inside (place l j) (place l j+j.w))
    (d : y.inside i.lo i.hi) (e : y.inside j.lo j.hi) : i=j := by
  by_cases ne : i=j
  · exact ne
  have := cross h k;have := cross k h
  have := strictSplit p m n ne d e;grind
end Cut68
