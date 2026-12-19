import Plus.Balls
/-! Exact half-open coverage and finite summation. Work over rational
coordinates, so tests at every rational point include all elementary cells. -/
open Contact
namespace Rect
set_option maxHeartbeats 1000000
def step (t x : Rat) : Rat := if x≤t then 1 else 0
def spike (t x : Rat) : Rat := if x=t then 1 else 0
theorem prev (xs : List Rat) (u : Rat) :
    ∃ v, v<u ∧ ∀ x∈xs, x<u → x≤v := by
  induction xs with
  | nil => exact ⟨u-1,by grind,by simp⟩
  | cons a l ih =>
    obtain ⟨v,lt,h⟩ := ih
    refine ⟨if a<u ∧ v<a then a else v,by grind,?_⟩
    intro x hx b
    rcases List.mem_cons.mp hx with rfl|z
    · grind
    · have := h x z b;grind

/-- Step functions separate the finite set of possible endpoints. -/
theorem arbitrary (xs : List Rat) (L : (Rat → Rat) → Rat)
    (sub : ∀ f g c, L (fun x => f x-c*g x)=L f-c*L g)
    (bound : ∀ f, (∀ x∈xs, f x=0) → L f=0)
    (steps : ∀ a, L (step a)=0) (f : Rat → Rat) : L f=0 := by
  have single (u : Rat) : L (spike u)=0 := by
    obtain ⟨v,h,k⟩ := prev xs u
    have b : L (fun x => spike u x - 1*(step u x-1*step v x))=0 := by
      apply bound
      intro x hx
      have := k _ hx
      unfold spike step;split <;> split <;> split <;> grind
    rw [sub,sub,steps,steps] at b;grind
  have vanish (ys : List Rat) (a : Rat → Rat) (m : ∀ x∈xs, x∉ys → a x=0) : L a=0 := by
    induction ys generalizing a with
    | nil => exact bound a (fun x hx => m x hx (by simp))
    | cons t l ih =>
      have b := ih (fun x => a x-a t*spike t x) (by
        intro x hx h
        by_cases e : x=t
        · rw [e];simp [spike];grind
        · have := m x hx (by simp [h,e]);simp [spike,e,this];grind)
      rw [sub,single] at b;grind
  exact vanish xs f (fun _ hx h => False.elim (h hx))

structure Box where
  l : Rat
  r : Rat
  b : Rat
  t : Rat
  deriving DecidableEq
def Box.w (p : Box) := p.r-p.l
def Box.h (p : Box) := p.t-p.b
def Box.ok (p : Box) := 0≤p.l ∧ p.l<p.r ∧ p.r≤1 ∧ 0≤p.b ∧ p.b<p.t ∧ p.t≤1
def Box.flip (p : Box) : Box := ⟨p.b,p.t,p.l,p.r⟩
def weight (f g : Rat → Rat) (p : Box) := (f p.r-f p.l)*(g p.t-g p.b)
def mass (ts : List Box) (f g : Rat → Rat) :=
  total ts (weight f g)-(f 1-f 0)*(g 1-g 0)
/-- The minus signs cancel in the product. For valid rectangles each
weight is the indicator of [left,right) x [bottom,top). -/
def covers (ts : List Box) := ∀ u v, mass ts (step u) (step v)=0
theorem indicator (u v : Rat) {p : Box} (h : p.ok) :
    weight (step u) (step v) p =
      if p.l≤u ∧ u<p.r ∧ p.b≤v ∧ v<p.t then 1 else 0 := by
  unfold weight step;unfold Box.ok at h;grind

def coords (ts : List Box) := 0::1::ts.flatMap (fun e => [e.l,e.r,e.b,e.t])
theorem sumEq {α : Type} (ys : List α) (f g : α → Rat) (e : ∀ y∈ys, f y=g y) :
    total ys f=total ys g := by
  apply congrArg List.sum; exact List.map_congr_left e
theorem sumZero {α : Type} (ys : List α) (f : α → Rat) (h : ∀ y∈ys, f y=0) :
    total ys f=0 := by
  induction ys with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    rw [cons,h.1,ih h.2];grind
theorem support (ts : List Box) (f g : Rat → Rat) (h : ∀ x∈coords ts, f x=0) :
    mass ts f g=0 ∧ mass ts g f=0 := by
  have a := h 0 (by simp [coords])
  have b := h 1 (by simp [coords])
  have c (p : Box) (hp : p∈ts) : f p.l=0 ∧ f p.r=0 ∧ f p.b=0 ∧ f p.t=0 := by
    refine ⟨h _ ?_,h _ ?_,h _ ?_,h _ ?_⟩ <;>
      apply List.mem_cons_of_mem <;> apply List.mem_cons_of_mem <;>
      apply List.mem_flatMap.mpr <;> exact ⟨p,hp,by simp⟩
  unfold mass
  rw [sumZero _ (weight f g) (by intro p hp;have := c _ hp;unfold weight;grind),
      sumZero _ (weight g f) (by intro p hp;have := c _ hp;unfold weight;grind),a,b]
  grind

theorem addL (ts : List Box) (g f h : Rat → Rat) (c : Rat) :
    mass ts (fun x => f x-c*h x) g=mass ts f g-c*mass ts h g := by
  unfold mass
  rw [sumEq _ (weight _ g) (fun a => weight f g a-c*weight h g a)
    (by intro e _;unfold weight;grind),minus,times];grind
theorem addR (ts : List Box) (g f h : Rat → Rat) (c : Rat) :
    mass ts g (fun x => f x-c*h x)=mass ts g f-c*mass ts g h := by
  unfold mass
  rw [sumEq _ (weight g _) (fun a => weight g f a-c*weight g h a)
    (by intro e _;unfold weight;grind),minus,times];grind
theorem integration {ts : List Box} (h : covers ts) (f g : Rat → Rat) :
    total ts (weight f g)=(f 1-f 0)*(g 1-g 0) := by
  have one (u : Rat) : mass ts (step u) g=0 :=
    arbitrary (coords ts) (mass ts (step u)) (addR _ _) (fun _ w => (support _ _ _ w).2) (h u) g
  have z := arbitrary (coords ts) (fun k => mass ts k g) (addL _ _) (fun _ w => (support _ _ _ w).1) one f
  unfold mass at z;grind

#print axioms integration
end Rect
