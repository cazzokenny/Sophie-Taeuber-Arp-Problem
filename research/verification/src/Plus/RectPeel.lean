import Plus.RectOutside
open Contact Poly Peel
namespace Rect.Census
set_option maxHeartbeats 950000
variable {q : Nat} {u v x y l s : Rat} {ts xs : List Box}
def ring (u v x y : Rat) (ts : List Box) :=
  valid ts ∧ equal 139 ts ∧ ∀ f g, total ts (weight f g)=
    (f x-f 0)*(g y-g 0)-(f u-f 0)*(g v-g 0)
theorem start (h : Notch 139 3 u v ts) : ring u v 1 1 ts := by
  refine ⟨h.correct,h.unit,?_⟩
  intro f g
  have j := integration h.pack f g;rw [cons] at j;dsimp only [weight,corner] at j;grind
theorem restricted {e : Box} (h : ring u v x y ts) (a : ts.Perm (e::xs)) :
    e.ok ∧ (139:Rat)*e.w*e.h=1 ∧ valid xs ∧ equal 139 xs := by
  have g := h.2.1 e (a.mem_iff.mpr (by simp))
  rw [Rat.natCast_ofNat] at g
  exact ⟨h.1 e (a.mem_iff.mpr (by simp)),g,
    fun _ he => h.1 _ (a.mem_iff.mpr (by simp [he])),
    fun _ he => h.2.1 _ (a.mem_iff.mpr (by simp [he]))⟩

theorem peelX (h : ring u v x y ts) (d : tally ts (full q 0 s)+1=ts.length)
    (a : 0<x) (b : 0<y) (c : x≠u) (miss : ¬small q x s)
    (ar : 139*(x-l)*y=1) :
    ∃ xs, ts.Perm (⟨l,x,0,y⟩::xs) ∧ ring u v l y xs := by
  obtain ⟨e,xs,p,_,k⟩ := uniqueOut d
  obtain ⟨o,m,g,j⟩ := restricted h p
  have r : ∀ f, weight (spike x) f e=f y-f 0 := by
    intro f;rw [←edgeX q s x miss p k,h.2.2]
    rw [show spike x x=1 by simp [spike],show spike x 0=0 by unfold spike;grind,
      show spike x u=0 by unfold spike;grind];grind
  obtain ⟨er,eb,et⟩ := bySide o b r
  unfold Box.w Box.h at m;rw [er,eb,et] at m
  have el : e.l=l := by
    have r := canc b (a:=139*(x-e.l)) (b:=139*(x-l)) (by grind)
    grind
  have E : e=⟨l,x,0,y⟩ := by cases e;congr <;> assumption
  subst e
  refine ⟨xs,p,g,j,?_⟩
  intro f t
  have z := h.2.2 f t;rw [perm p,cons] at z
  dsimp only [weight] at z;grind

theorem peelY (h : ring u v x y ts) (d : tally ts (across q s)+1=ts.length)
    (a : 0<x) (b : 0<y) (c : y≠v) (miss : ¬small q y s)
    (ar : 139*x*(y-l)=1) :
    ∃ xs, ts.Perm (⟨0,x,l,y⟩::xs) ∧ ring u v x l xs := by
  obtain ⟨e,xs,p,_,k⟩ := uniqueOut d
  obtain ⟨o,m,g,j⟩ := restricted h p
  have r : ∀ f, weight f (spike y) e=f x-f 0 := by
    intro f;rw [←edgeY q s y miss p k,h.2.2]
    rw [show spike y y=1 by simp [spike],show spike y 0=0 by unfold spike;grind,
      show spike y v=0 by unfold spike;grind];grind
  have i := moment (v:=spike y e.t-spike y e.b) a o.2.1 r
  have et : e.t=y := by unfold spike at i;grind
  obtain ⟨_,el,er⟩ := i
  unfold Box.w Box.h at m;rw [el,er,et] at m
  have eb : e.b=l := by
    have r := canc a (a:=139*(y-e.b)) (b:=139*(y-l)) (by grind)
    grind
  have E : e=⟨0,x,l,y⟩ := by cases e;congr <;> assumption
  subst e
  refine ⟨xs,p,g,j,?_⟩
  intro f t
  have z := h.2.2 f t;rw [perm p,cons] at z
  dsimp only [weight] at z;grind

def inner (u v : Rat) : Box := ⟨0,u,v,4*v/3⟩
theorem insideStrip (h : ring u v x y ts) (d : tally ts (across q s)+1=ts.length)
    (a : 0<u) (_b : 0<v) (c : y≠v) (miss : ¬small q v s)
    (ar : 139*u*v=3) : ∃ xs, ts.Perm (inner u v::xs) := by
  obtain ⟨e,xs,p,_,k⟩ := uniqueOut d
  obtain ⟨o,m,_⟩ := restricted h p
  have r : ∀ f : Rat → Rat, (f e.r-f e.l)*(spike v e.b-spike v e.t)=f u-f 0 := by
    intro f;have z := h.2.2 f (spike v)
    rw [edgeY q s v miss p k,show spike v v=1 by simp [spike],show spike v 0=0 by unfold spike;grind,
      show spike v y=0 by unfold spike;grind] at z
    unfold weight at z;grind
  have i := moment a o.2.1 r
  have eb : e.b=v := by unfold spike at i;grind
  obtain ⟨_,el,er⟩ := i
  unfold Box.w Box.h at m;rw [el,er,eb] at m
  have et : e.t=4*v/3 := by
    have l := Rat.div_mul_cancel (a:=4*v) (b:=3) (by decide)
    have g : 3*e.t=4*v := canc a (by grind)
    grind
  have E : e=inner u v := by cases e;unfold inner;congr <;> assumption
  exact ⟨xs,by rwa [←E]⟩
#print axioms insideStrip
end Rect.Census
