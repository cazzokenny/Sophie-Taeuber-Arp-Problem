import Plus.RailSummation
open Poly Poly.Edge Contact Fork
open Two20
namespace Rail20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z : Int} {ps : List Box} {q C D : Box}

variable (H : Setting p s k t ps C D)
include H

def square (s x z : Int) := (((z-x:Int):Rat)*(s:Rat)⁻¹)^2

omit H in
theorem areaCost (v : still q) (s : Int) :
    cost (square s) q= -(q.area:Rat)*((s:Rat)⁻¹)^2 := by
  have a : q.area=2*(q.b-q.a)*(q.f-q.e) := by
    unfold Box.area;obtain ⟨i,j⟩ := v;rw [i,j];grind
  rw [a];simp only [cost,square,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat];grind

theorem gapRegular (l : Large p) : O p (total (away s k t ps) (cost (square s))) := by
  classical
  let v := fun x z => if Reg p s (z-x) then (0:Rat) else square s x z
  have h := sumCostZero (away s k t ps) v (by
    intro i j d
    exact cancellation H l (by intro u;exact d (if_pos u)))
  have e (i j : Int) : O p (square s i j-v i j) := by
    by_cases o : Reg p s (j-i)
    · unfold v;rw [if_pos o]
      exact (O.sq o).change (by unfold square;grind)
    unfold v;rw [if_neg o];exact (O.zero p).change (by grind)
  let L := away s k t ps
  have b : O p (total L (fun q => cost (square s) q-cost v q)) := by
    apply O.totalList
    intro q _
    apply ((((e q.a q.e).add (e q.b q.f)).sub (e q.a q.f)).sub (e q.b q.e)).change
    unfold cost;grind
  rw [minus] at b;unfold L at b;rw [h] at b;exact b.change (by grind)

theorem gapCount (L : List Box) (d : ∀ q∈L,q∈ps ∧ still q) :
    (p:Rat)*total L (cost (square s))= -6*L.length := by
  induction L with
  | nil => simp [nil]
  | cons q L ih =>
    rw [List.forall_mem_cons] at d
    have f := ih d.2
    have h := normalizedArea H.g d.1.1
    rw [cons,areaCost d.1.2,List.length_cons,Rat.natCast_add];grind

omit H in
theorem loseOne (F : Box → Bool) (L : List Box) (m : q∈L) (b : F q=false) :
    (L.filter F).length<L.length := by
  induction L with
  | nil => contradiction
  | cons r L ih =>
    rw [List.filter_cons,List.length_cons]
    have := List.length_filter_le F L
    split
    · rw [List.length_cons];apply Nat.succ_lt_succ;apply ih
      simp only [List.mem_cons] at m;grind
    omega

/-- Every tile without horizontal motion lies on one common level.
An extra level would consist of a proper set of rectangles, of area
integral at p. The corner sum avoids a limiting path argument. -/
theorem noGap (l : Large p) : away s k t ps=[] := by
  let L := away s k t ps
  have a : L.length<p := by
    rw [←H.g.count]
    exact loseOne _ _ (inPair H.e).1 (by simp [layer,(anchors H).1])
  have b := gapCount H L (by
    intro q m
    have r := List.mem_filter.mp m
    exact ⟨r.1,(of_decide_eq_true r.2).1⟩)
  have h : tiny p ((6*L.length:Nat):Rat) := by
    apply (tiny.of (gapRegular H l).neg).change
    rw [Rat.natCast_mul];unfold L at b ⊢;grind
  have j := (Junction.cop l.prime (Junction.nondiv (n:=6) (by decide)
    (by have := l.lower;omega))).dvd_of_dvd_mul_left h.divides
  have c : L.length=0 := by
    by_cases r : 0<L.length
    · exact False.elim (Junction.nondiv r a j)
    omega
  exact List.length_eq_zero_iff.mp c

theorem common (l : Large p) (m : q∈ps) (v : ¬moves q) :
    rank s k t ps q.a q.e=t := by
  rcases other H.g H.e m v with i|rfl|rfl
  · by_cases u : rank s k t ps q.a q.e=t
    · exact u
    have b : q∈away s k t ps := List.mem_filter.mpr ⟨m,decide_eq_true ⟨i,u⟩⟩
    rw [noGap H l] at b;contradiction
  · exact (anchors H).1
  exact (anchors H).2

theorem central (l : Large p) (m : q∈ps) (v : ¬moves q) :
    t-s≤q.a ∧ q.b≤t+k ∧ t-s≤q.e ∧ q.f≤t+k := by
  have b := H.g.ok _ m;unfold Box.ok at b
  have e := limits H.g m
  have i := extentRank H (x:=q.a) (z:=q.e) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have j := extentRank H (x:=q.b) (z:=q.f) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  dsimp only at i j
  rw [level H m v (by unfold Point;omega),common H l m v] at j
  rw [common H l m v] at i;omega
end Rail20
