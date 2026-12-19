import Plus.Nested
import Plus.Symmetry
open Poly Peel
namespace Junction.Inner
set_option maxHeartbeats 1400000
def G (s c : Int) : Box := ⟨-s,c,-s,s,-s,c⟩
def insideG (s c u v : Int) := -s<u ∧ u<c ∧ -s<v ∧ v<s ∧ -s<u+v ∧ u+v<c
def raysG (s c u v : Int) (a b d : Box) :=
  ∀ t : Cell,
   (a.has t ↔ (G s c).has t ∧ v≤t.y ∧ u+v≤t.z) ∧
   (b.has t ↔ (G s c).has t ∧ u≤t.x ∧ t.y<v) ∧
   (d.has t ↔ (G s c).has t ∧ t.x<u ∧ t.z<u+v)
def revG (s c u v : Int) (a b d : Box) :=
  ∀ t : Cell,
   (a.has t ↔ (G s c).has t ∧ t.y<v ∧ t.z<u+v) ∧
   (b.has t ↔ (G s c).has t ∧ t.x<u ∧ v≤t.y) ∧
   (d.has t ↔ (G s c).has t ∧ u≤t.x ∧ u+v≤t.z)
def top (s c u v : Int) : Box := ⟨max (-s) (u+v-s),c-v,v,s,u+v,c⟩
def base (s u v : Int) : Box := ⟨-s,u,max (-s) (-s-u),min s (u+v+s),-s,u+v⟩
def side (s c u : Int) : Box := ⟨u,c,-s,0,u-s,c⟩
variable {s c u v : Int} {a b d : Box}
theorem tight (e : insideG s c u v) (w : 0<c) (l : 0≤v)
    (q : raysG s c u v a b d) (ha : a.ok) (hd : d.ok) :
    a=top s c u v ∧ d=base s u v := by
  unfold insideG at e
  constructor
  · apply Junction.ext ha (by simp [top,Box.ok];omega)
    intro t;rw [(q t).1];have := t.low;have := t.high
    simp only [Box.has,G,top];omega
  · apply Junction.ext hd (by simp [base,Box.ok];omega)
    intro t;rw [(q t).2.2];have := t.low;have := t.high
    simp only [Box.has,G,base];omega

theorem areas (s c u v : Int) :
    (top s c u v).area=2*(c-u-v)*(s-v)-(max (-(u+v)) 0)^2 ∧
    (base s u v).area=2*(s+u)*(s+u+v)-(max u 0)^2-(max (u+v) 0)^2 := by
  simp only [top,base,Box.area]
  constructor <;> grind

theorem arms (e : insideG s c u 0) (w : 0<c) (l : 0<u)
    (q : raysG s c u 0 a b d) (ha : a.ok) (hb : b.ok) (hd : d.ok) :
    Cong (tile (c-u) s 0) a ∧ Cong (tile (c-u) s 0) b ∧ d=G s u := by
  obtain ⟨rfl,rfl⟩ := tight e w (by omega) q ha hd
  unfold insideG at e
  have z : b=side s c u := by
    apply Junction.ext hb (by simp [side,Box.ok];omega)
    intro t;rw [(q t).2.1];have := t.low;have := t.high
    simp only [Box.has,G,side];omega
  subst b
  have g : move (tile (c-u) s 0) u (-s)=side s c u := by
    simp only [move,side,tile,Box.mk.injEq];omega
  have k : reflX (side s c u)=top s c u 0 := by
    simp only [side,top,reflX,mirror,turn,Box.mk.injEq];grind
  have r : Cong (tile (c-u) s 0) (side s c u) := g ▸ Cong.move (tile (c-u) s 0) u (-s)
  refine ⟨r.trans (k ▸ reflCong (side s c u)),r,?_⟩
  simp only [base,G,Box.mk.injEq];grind
end Junction.Inner
