import Plus.Step68Flux
namespace Seam68
open Cut68
set_option maxHeartbeats 1100000
variable {E V : Type} [DecidableEq V]
variable (s t : E → V) (z z' : V → Rat) (w w' : E → Rat)
def rise (e : E) := z (t e) - z (s e)
def work (e : E) := (rise s t z e - rise s t z' e)*(w e - w' e)
def Match (l : List E) := ∀ v, z v=z' v ∨ flow s t w l v=flow s t w' l v
def positive (e : E) := 0<rise s t z e ∧ 0<w e
def area (e : E) := rise s t z e * w e
def ordinary (e : E) := positive s t z w e ∧ positive s t z' w' e ∧
    area s t z w e=area s t z' w' e

theorem compareFlow (l : List E) (v : V) :
    flow s t (fun e => w e-w' e) l v=flow s t w l v-flow s t w' l v := by
  unfold flow;rw [←diff];apply rewriteSum;intros;grind

theorem identity (l : List E) (p : Match s t z z' w w' l) :
    tot l (work s t z z' w w')=0 := by
  have h : test s t (fun e => w e-w' e) l (fun v => z' v-z v)=0 := by
    apply conserve
    intro v hv
    rw [compareFlow]
    have := p v;grind
  rw [←h]
  apply rewriteSum
  intro i _
  unfold work rise;grind

variable {a b u v : Rat}
theorem lower (pa : 0<a) (pv : 0<v) (h : a≤b) (w : a*u≥b*v) : v≤u := by
  have := Rat.mul_le_mul_of_nonneg_right h (show 0≤v by grind)
  by_cases q : u<v
  · have := Rat.mul_lt_mul_of_pos_left q pa;grind
  grind

theorem strict (pa : 0<a) (pv : 0<v) (h : a<b) (w : a*u=b*v) : v<u := by
  have := Rat.mul_lt_mul_of_pos_right h pv
  have := Rat.mul_lt_mul_left (a:=v) (b:=u) pa
  grind

theorem negative (pa : 0<a) (pb : 0<b) (pu : 0<u) (pv : 0<v) (e : a*u=b*v) :
    (a=b ∧ u=v) ∨ (a-b)*(u-v)<0 := by
  by_cases h : a=b
  · have := Rat.mul_lt_mul_left (a:=u) (b:=v) pa
    have := Rat.mul_lt_mul_left (a:=v) (b:=u) pa
    subst b;grind
  by_cases k : a<b
  · have j := strict pa pv k e
    have := Rat.mul_pos (show 0<b-a by grind) (show 0<u-v by grind)
    grind
  have j := strict pb pu (show b<a by grind) e.symm
  have := Rat.mul_pos (show 0<a-b by grind) (show 0<v-u by grind)
  grind

variable {s t : E → V} {z z' : V → Rat} {w w' : E → Rat}
variable {l : List E} {i : E}
omit [DecidableEq V] in
theorem nonpositive (h : ordinary s t z z' w w' i) : work s t z z' w w' i≤0 := by
  obtain ⟨⟨pa,pu⟩,⟨pb,pv⟩,e⟩ := h
  unfold area at e
  unfold work
  rcases negative pa pb pu pv e with ⟨u,v⟩|h
  · rw [u,v];grind
  exact Rat.le_of_lt h

theorem uncharged {f : E → Rat} (q : tot l f=0) (h : ∀ j∈l, f j≤0) (m : i∈l) :
    f i=0 := by
  have r := gap (g:=fun _ => 0) (d:=-f i) m h (by grind)
  rw [zeroSum (f:=fun _ => 0) (by intros;rfl)] at r
  have := h i m;grind

omit [DecidableEq V] in
theorem recover (q : work s t z z' w w' i=0) (h : ordinary s t z z' w w' i) :
    rise s t z i=rise s t z' i ∧ w i=w' i := by
  obtain ⟨⟨pa,pu⟩,⟨pb,pv⟩,e⟩ := h
  unfold area at e
  have := negative pa pb pu pv e;unfold work at q;grind

theorem seam (p : Match s t z z' w w' l)
    (k : ∀ j∈l, rise s t z j=rise s t z' j ∨ ordinary s t z z' w w' j)
    (m : i∈l) (h : ordinary s t z z' w w' i) :
    rise s t z i=rise s t z' i ∧ w i=w' i := by
  have q := identity _ _ _ _ _ _ l p
  apply recover _ h
  apply uncharged q _ m
  intro j n
  rcases k j n with r|r
  · unfold work;rw [r];grind
  exact nonpositive r

theorem sameFlow (h : ∀ j∈l, w j=w' j) (s t : E → V) (r : V) :
    flow s t w l r=flow s t w' l r := by
  apply rewriteSum
  intro j n;rw [h j n]

-- Put the single marked tile first. Its endpoint r must be an internal vertex.
def Moving (s t : E → V) (z z' : V → Rat) (w w' : E → Rat) (l : List E) (i : E) :=
  Match s t z z' w w' (i::l) ∧ positive s t z w i ∧ positive s t z' w' i ∧
  (∀ j∈l, ordinary s t z z' w w' j) ∧
  ∃ r, (r=s i ∨ r=t i) ∧ s i≠t i ∧ flow s t w (i::l) r=flow s t w' (i::l) r

theorem zeroAtMark (h : Moving s t z z' w w' l i) (cost : work s t z z' w w' i≤0) :
    w i=w' i := by
  obtain ⟨p,_,_,o,r,q,d,k⟩ := h
  have b : ∀ j∈i::l, work s t z z' w w' j≤0 := by
    intro j m;rcases List.mem_cons.mp m with rfl|m
    · exact cost
    exact nonpositive (o j m)
  have f : ∀ j∈l, w j=w' j := by
    intro j n
    exact (recover (uncharged (identity _ _ _ _ _ _ _ p) b
      (List.mem_cons_of_mem i n)) (o j n)).2
  have e := sameFlow f s t r
  unfold flow at k e
  rw [add,add,e] at k
  unfold δ at k
  rcases q with rfl|rfl <;> grind

theorem increases (h : Moving s t z z' w w' l i)
    (q : area s t z w i<area s t z' w' i) : rise s t z i<rise s t z' i := by
  have a := h.2.1.1;have b := h.2.2.1.1;have u := h.2.1.2
  unfold area at q
  by_cases r : rise s t z i<rise s t z' i
  · exact r
  have m : rise s t z' i≤rise s t z i := by grind
  have v := lower b u m (show rise s t z' i*w' i≥rise s t z i*w i by grind)
  have t₁ := Rat.mul_nonneg (show 0≤rise s t z i-rise s t z' i by grind)
    (show 0≤w' i-w i by grind)
  have e := zeroAtMark h (by unfold work;grind)
  have := Rat.mul_le_mul_of_nonneg_right m (show 0≤w i by grind)
  rw [←e] at q;grind
end Seam68
