import Plus.Step68Cuts
namespace Cut68
open Tile
set_option maxHeartbeats 1400000

structure Straightened (l : List Tile) (a b : Bar) (W A : Rat) : Prop where
  positive : a.y<b.y ∧ 0<W
  extrema : ∀ i∈l, (i.lo=a.y → i.low=a) ∧ (i.hi=b.y → i.high=b)
  rectangle : ∀ i∈l, i.lo<i.hi ∧ 0<i.w ∧ i.w*(i.hi-i.lo)=A ∧
    a.y≤i.lo ∧ i.hi≤b.y ∧ 0≤place l i ∧ place l i+i.w≤W
  cover : ∀ x y : Point, x.inSeg 0 W → y.inSeg a.y b.y →
    ∃ i∈l, x.inSeg (place l i) (place l i+i.w) ∧ y.inSeg i.lo i.hi
  separate : ∀ x y : Point, ∀ i∈l, ∀ j∈l,
    x.inside (place l i) (place l i+i.w) → x.inside (place l j) (place l j+j.w) →
    y.inside i.lo i.hi → y.inside j.lo j.hi → i=j
  preserve : ∀ y : Point, ∀ i∈l, ∀ j∈l, y.inside i.lo i.hi → y.inside j.lo j.hi →
    (before i j ↔ place l i+i.w≤place l j)
  sections : ∀ y, a.y≤y → y<b.y → width l y=W ∧
    ∀ i∈l, i.live y → place l i=tot l (part i y)
  area : W*(b.y-a.y)=tot l (fun _ => A)

variable {l Ω : List Tile} {a b : Bar} {A : Rat}

theorem areaIdentity (p : Network l a b) (eq : ∀ j∈l, j.w*j.height=A) :
    flux l a*(b.y-a.y)=tot l (fun _ => A) := by
  have q : test low high w l (fun u => -u.y)=tot l (fun _ => A) := by
    apply rewriteSum
    intro j m
    have e := eq j m;unfold height lo hi at e;grind
  rw [terminals _ _ _ _ p.ne p.interior] at q
  have := returnFlow p
  unfold flux at *;grind

theorem pack (p : Network l a b) (nd : l.Nodup) (ne : l≠[])
    (eq : ∀ j∈l, j.w*j.height=A) : Straightened l a b (flux l a) A := by
  refine ⟨terminalsStrict p ne,fun _ m => ⟨uniqueBottom p m,uniqueTop p m⟩,
    ?_,fun _ _ => coverPoint p nd ne,fun _ _ _ m _ n => uniquePoint p m n,
    fun _ _ m _ n => ordering p m n,?_,areaIdentity p eq⟩
  · intro i m
    have g := p.individual i m
    exact ⟨g.vert,g.hor,eq i m,(bounds p m).1,(bounds p m).2.1,internal p m⟩
  intro y s t
  exact ⟨by rw [widthCycle p,if_pos ⟨s,t⟩],fun i m => fixed p m⟩

-- No input connectivity hypothesis is needed. Currents use the sign
-- "upwards at the lower end", the negative of the paper's convention.
theorem straightening (p : Paving Ω) (sub : ∀ i∈l, i∈Ω) (nd : l.Nodup)
    (s : ∀ c, endpoint l c → Support Ω c) (eq : ∀ j∈l, j.w*j.height=A)
    (ne : a≠b) (two : ∀ c, current l c≠0 ↔ c=a ∨ c=b) :
    Straightened l a b (flux l a) A ∨ Straightened l b a (flux l b) A := by
  have f := selected p s sub
  have e : l≠[] := by
    intro h
    have g := (two a).mpr (.inl rfl)
    rw [h] at g;exact g rfl
  have z (c : Bar) (x : c≠a) (y : c≠b) : current l c=0 := by have := two c;grind
  rcases (show a.y≤b.y ∨ b.y≤a.y from Rat.le_total) with t|t
  · exact .inl (pack (fromAreas f eq ne t z) nd e eq)
  exact .inr (pack (fromAreas f eq (Ne.symm ne) t (fun c u v => z c v u)) nd e eq)

def levelCurrent (l : List Tile) := flow lo hi (fun i => 1/i.height) l

theorem afterMerging (p : Network l a b) (ne : l≠[])
    (h : ∀ c, c≠a → c≠b → current l c=0)
    (u : current l a≠0) (v : current l b≠0) (y : Rat) :
    levelCurrent l y≠0 ↔ y=a.y ∨ y=b.y := by
  have t := (terminalsStrict p ne).1
  have r : levelCurrent l y =
      δ y a.y*current l a + δ y b.y*current l b :=
    terminals low high (fun i => 1/i.height) l p.ne h (fun c => δ y c.y)
  rw [r];unfold δ;split <;> split <;> grind
end Cut68
