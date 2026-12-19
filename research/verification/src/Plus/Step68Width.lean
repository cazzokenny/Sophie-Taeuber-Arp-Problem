import Plus.Step68Supports
namespace Cut68
open Tile
set_option maxHeartbeats 1200000

def current (l : List Tile) := flow low high (fun j => 1/j.height) l
def flux (l : List Tile) := flow low high w l
def width (l : List Tile) (y : Rat) := tot l (fun j => if j.live y then j.w else 0)
def below (x : Rat) (b : Bar) : Rat := if b.y≤x then 1 else 0
structure Network (l : List Tile) (a b : Bar) : Prop extends Family l where
  ne : a≠b
  asc : a.y≤b.y
  interior : ∀ c, c≠a → c≠b → flux l c=0
variable {l : List Tile} {a b : Bar} {A x y : Rat} {i j : Tile}

theorem fromAreas (f : Family l) (eq : ∀ j∈l, j.w*j.height=A)
    (h : a≠b) (p : a.y≤b.y) (z : ∀ c, c≠a → c≠b → current l c=0) : Network l a b := by
  refine ⟨f,h,p,?_⟩
  intro c ha hb
  have r : flux l c=A*current l c := by
    unfold flux current flow
    rw [←scale]
    apply rewriteSum
    intro j m
    have v := (f.individual j m).vert
    have r : 1/j.height*j.height=1 := Rat.div_mul_cancel (by unfold height;grind)
    rw [←eq j m];grind
  rw [r,z c ha hb];grind

theorem cutWidth (p : Family l) (x : Rat) :
    width l x=test low high w l (below x) := by
  apply rewriteSum
  intro i m
  have := (p.individual i m).vert
  unfold below live lo hi at *
  split <;> split <;> split <;> grind

theorem returnFlow (p : Network l a b) : flux l a+flux l b=0 := by
  have h := terminals low high w l p.ne p.interior (fun _ => 1)
  rw [show test low high w l (fun _ => 1)=0 from zeroSum (by intros;grind)] at h
  unfold flux;grind

theorem widthCycle (p : Network l a b) (x : Rat) :
    width l x=if a.y≤x ∧ x<b.y then flux l a else 0 := by
  rw [cutWidth p.toFamily,terminals _ _ _ _ p.ne p.interior]
  have z := returnFlow p;have := p.asc
  unfold flux at *;unfold below
  split <;> split <;> split <;> grind

theorem occupied (p : Network l a b) (m : i∈l) (d : i.live x) :
    a.y≤x ∧ x<b.y ∧ 0<flux l a := by
  have f : i.w≤width l x := by
    unfold width
    have h := term (f:=fun j => if j.live x then j.w else 0) m (by
      intro j n;have := (p.individual j n).hor;dsimp only;split <;> grind)
    dsimp only at h;rw [if_pos d] at h;exact h
  have := (p.individual i m).hor
  rw [widthCycle p x] at f
  split at f <;> grind

theorem startLive (p : Family l) (m : i∈l) : i.live i.lo :=
  ⟨Rat.le_refl,(p.individual i m).vert⟩

theorem bounds (p : Network l a b) (m : i∈l) :
    a.y≤i.lo ∧ i.hi≤b.y ∧ 0<flux l a := by
  obtain ⟨s,t,w⟩ := occupied p m (startLive p.toFamily m)
  have u : i.hi≤b.y := by
    by_cases g : i.hi≤b.y
    · exact g
    have := occupied (x:=b.y) p m (by unfold live;grind)
    grind
  exact ⟨s,u,w⟩

theorem terminalsStrict (p : Network l a b) (h : l≠[]) :
    a.y<b.y ∧ 0<flux l a := by
  obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil l h
  have := occupied p m (startLive p.toFamily m)
  grind

-- The only bars met at extremal levels are the two actual terminals.
theorem uniqueBottom (p : Network l a b) (m : i∈l) (e : i.lo=a.y) :
    i.low=a := by
  have z (j : Tile) (n : j∈l) : j.high≠i.low := by
    have u := (bounds p n).1
    have v := (p.individual j n).vert
    unfold lo hi at *;grind
  have c := term (f:=fun j => j.w*(δ i.low j.low - δ i.low j.high)) m (by
    intro j n
    have := (p.individual j n).hor
    dsimp only;unfold δ;rw [if_neg (z j n)];split <;> grind)
  change _≤flux l i.low at c
  have h := (p.individual i m).hor
  have v := occupied p m (startLive p.toFamily m)
  dsimp only at c;unfold δ at c;rw [if_pos rfl,if_neg (z i m)] at c
  by_cases d : i.low=a
  · exact d
  have k : i.low≠b := by unfold lo at *;grind
  rw [p.interior _ d k] at c;grind

theorem uniqueTop (p : Network l a b) (m : i∈l) (e : i.hi=b.y) :
    i.high=b := by
  have z (j : Tile) (n : j∈l) : j.low≠i.high := by
    have u := (bounds p n).2.1
    have v := (p.individual j n).vert
    unfold lo hi at *;grind
  let f := fun j : Tile => j.w*(δ i.high j.low - δ i.high j.high)
  have c := gap (f:=f) (g:=fun _ => 0) (d:=i.w) m (by
    intro j n
    have := (p.individual j n).hor
    unfold f δ;rw [if_neg (z j n)];split <;> grind) (by
    unfold f δ;rw [if_neg (z i m),if_pos rfl];grind)
  rw [zeroSum (f:=fun _ => 0) (by intros;rfl)] at c
  change flux l i.high+i.w≤0 at c
  have h := (p.individual i m).hor
  have v := occupied p m (startLive p.toFamily m)
  by_cases d : i.high=b
  · exact d
  have k : i.high≠a := by unfold hi at *;grind
  rw [p.interior _ k d] at c;grind
end Cut68
