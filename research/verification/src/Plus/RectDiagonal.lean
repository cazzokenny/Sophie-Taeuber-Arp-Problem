import Plus.RectData
open Poly Peel Contact
namespace Rect.Census
set_option maxHeartbeats 1400000
variable {x y a b d : Rat}
/-- The third family has equation x+d*y=c in rescaled axes. A skew
parallelogram is a band in this family intersected with one axis band. -/
structure Skew where
  alongX : Bool
  a : Rat
  b : Rat
  lo : Rat
  hi : Rat
def Skew.axis (e : Skew) (x y : Rat) := if e.alongX then x else y
def Skew.ok (e : Skew) := e.a<e.b ∧ e.lo<e.hi
def hit (d x y : Rat) (e : Skew) : Rat :=
  if e.a≤e.axis x y ∧ e.axis x y<e.b ∧ e.lo≤x+d*y ∧ x+d*y<e.hi then 1 else 0

theorem avoid (xs : List Rat) (l : a<b) : ∃ r, a<r ∧ r<b ∧ r∉xs := by
  obtain ⟨v,g,t⟩ := prev (a::xs) b
  have h := t a (by simp) l
  have z : v<(v+b)*(1/2) ∧ (v+b)*(1/2)<b := by
    rw [show (1:Rat)/2=2⁻¹ by decide +kernel];grind
  refine ⟨(v+b)*(1/2),by grind,z.2,?_⟩
  intro e
  have := t _ (List.mem_cons_of_mem _ e) z.2;grind

theorem lastSide (ss : List Skew) (h : ss≠[]) :
    ∃ e∈ss, ∀ i∈ss, i.hi≤e.hi := by
  induction ss with
  | nil => exact False.elim (h rfl)
  | cons e l ih =>
    by_cases u : l=[]
    · subst l;exact ⟨e,by simp,by simp;grind⟩
    obtain ⟨p,t,k⟩ := ih u
    by_cases g : e.hi≤p.hi
    · exact ⟨p,by simp [t],List.forall_mem_cons.mpr ⟨g,k⟩⟩
    exact ⟨e,by simp,List.forall_mem_cons.mpr ⟨by grind,by intro i hi;have := k _ hi;grind⟩⟩

theorem atSide (D : 0<d) (xs : List Rat) {e : Skew} (h : e.ok) :
    ∃ x y, y∉xs ∧ x+d*y=e.hi ∧ e.a<e.axis x y ∧ e.axis x y<e.b := by
  by_cases c : e.alongX=true
  · obtain ⟨x,l,r,m⟩ := avoid (xs.map (fun z => e.hi-d*z)) h.1
    let y := (e.hi-x)/d
    have b : y*d=e.hi-x := Rat.div_mul_cancel (by grind)
    refine ⟨x,y,?_,by grind,by simpa [Skew.axis,c] using l,by simpa [Skew.axis,c] using r⟩
    intro v
    exact m (List.mem_map.mpr ⟨y,v,by grind⟩)
  obtain ⟨y,l,r,m⟩ := avoid xs h.1
  exact ⟨e.hi-d*y,y,m,by grind,by simpa [Skew.axis,c] using l,by simpa [Skew.axis,c] using r⟩

theorem lowerPoint (D : 0<d) (xs : List Rat) {e : Skew} (h : e.ok)
    (m : y∉xs) (l : x+d*y=e.hi) (u : e.a<e.axis x y) (v : e.axis x y<e.b) :
    ∃ z, (∀ w∈xs,step z w=step y w) ∧ hit d x z e=1 := by
  let r := (e.lo-x)/d
  have j : r*d=e.lo-x := Rat.div_mul_cancel (by grind)
  have k : r<y := by
    by_cases g : r<y
    · exact g
    have := Rat.mul_le_mul_of_nonneg_right (show y≤r by grind) (show 0≤d by grind)
    have := h.2;grind
  obtain ⟨z,w,t⟩ := prev (r::e.a::xs) y
  refine ⟨z,?_,?_⟩
  · intro c hc
    have f := t c (by simp [hc])
    have g : c≠y := by grind
    unfold step;grind
  have s := t _ (by simp) k
  have i := t e.a (by simp)
  have f := Rat.mul_le_mul_of_nonneg_right s (show 0≤d by grind)
  have g := Rat.mul_lt_mul_of_pos_left w D
  unfold hit;apply if_pos;unfold Skew.axis at *;grind

def tiling (d : Rat) (ts : List Box) (ss : List Skew) :=
  ∀ x y, mass ts (step x) (step y)+total ss (hit d x y)=0

theorem flat (D : 0<d) {ts : List Box} {ss : List Skew}
    (ok : ∀ e∈ss,e.ok) (h : tiling d ts ss) : ss=[] := by
  by_cases n : ss=[]
  · exact n
  obtain ⟨e,he,mx⟩ := lastSide _ n
  obtain ⟨x,y,m,l,u,v⟩ := atSide D (coords ts) (ok _ he)
  have a := h x y
  rw [sumZero _ (hit d x y) (by intro i hi;have := mx _ hi;unfold hit;grind)] at a
  obtain ⟨z,agree,one⟩ := lowerPoint D _ (ok _ he) m l u v
  have b := (support ts (fun w => step z w-1*step y w) (step x)
    (by intro i hi;dsimp only;rw [agree _ hi];grind)).2
  rw [addR] at b
  have c := h x z
  have t : total ss (hit d x z)=0 := by grind
  have := (massZero ss (hit d x z) (by intro i hi;unfold hit;grind)).2 t e he
  grind
#print axioms flat
end Rect.Census
