import Std
/-! A finite-dimensional elimination lemma, without a rank oracle. -/
open Lean.Grind
namespace LinearProof
variable {K ι : Type} [Field K]
def plus (x : ι → K) (c : K) (y : ι → K) := fun i => x i + c * y i
def lin (f : (ι → K) → (ι → K)) : Prop :=
  ∀ (x y : ι → K) (c : K) (i : ι), f (plus x c y) i = f x i + c * f y i
def onSet (s : List ι) (x : ι → K) := ∀ i, i ∉ s → x i = 0

theorem lin.zero {f : (ι → K) → (ι → K)} (h : lin f) (i : ι) :
    f (fun _ => 0) i = 0 := by
  have z := h (fun _ => 0) (fun _ => 0) 1 i
  have he : (plus (fun _ => 0) (1 : K) (fun _ : ι => 0)) = (fun _ => 0) := by
    funext; dsimp [plus]; grind
  rw [he] at z
  grind

theorem eliminate (s t : List ι) (hs : s.Nodup) (ht : t.Nodup) (eq : s.length=t.length)
    (f : (ι → K) → (ι → K)) (linf : lin f)
    (maps : ∀ x, onSet s x → onSet t (f x))
    (ker : ∀ x, onSet s x → (∀ i, f x i=0) → ∀ i, x i=0) :
    ∀ y, onSet t y → ∃ x, onSet s x ∧ f x = y := by
  classical
  induction s generalizing t f with
  | nil =>
    intro y hy
    have hh : t=[] := by simpa using eq.symm
    subst t
    exact ⟨fun _ => 0,fun _ _ => rfl,funext fun i => (linf.zero i).trans (hy i (by simp)).symm⟩
  | cons a l ih =>
    intro y hy
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hs
    let v : ι → K := fun i => if i=a then 1 else 0
    have h1 : v a=1 := by simp [v]
    have vs : onSet (a::l) v := by intro i hi; simp at hi; simp [v,hi.1]
    have nz : ∃ j, f v j ≠ 0 := by
      apply Classical.byContradiction
      intro h
      have hz := ker v vs (fun i => Classical.byContradiction (fun hi => h ⟨i,hi⟩)) a
      rw [h1] at hz;grind
    obtain ⟨j,hj⟩ := nz
    have mem : j ∈ t := by
      exact Classical.byContradiction (fun h => hj (maps v vs j h))
    let w := f v
    let r := (w j)⁻¹
    have one : r*w j = 1 := Field.inv_mul_cancel hj
    let proj := fun (y : ι → K) i => y i - y j * r * w i
    have projs (x : ι → K) (hx : onSet t x) : onSet (t.erase j) (proj x) := by
      intro i hi
      by_cases hh : i=j
      · subst i
        dsimp [proj];rw [Semiring.mul_assoc,one];grind
      · have p := hx i fun hm => hi (ht.mem_erase_iff.mpr ⟨hh,hm⟩)
        have q : w i = 0 := maps v vs i fun hm => hi (ht.mem_erase_iff.mpr ⟨hh,hm⟩)
        dsimp [proj]; rw [p,q];grind
    let g := fun x => proj (f x)
    have glin : lin g := by
      intro x z c i
      dsimp only [g,proj]
      rw [linf x z c i,linf x z c j]
      grind
    have inc (x : ι → K) (hx : onSet l x) : onSet (a::l) x :=
      fun i h => hx i (fun hl' => h (List.mem_cons_of_mem a hl'))
    have gm (x) (hx : onSet l x) : onSet (t.erase j) (g x) := projs _ (maps x (inc x hx))
    have closed (x) (hx : onSet l x) (c : K) : onSet (a::l) (plus x c v) := by
      intro i hi
      unfold plus; rw [inc x hx i hi, vs i hi];grind
    have gk (x) (hx : onSet l x) (h : ∀ i, g x i=0) : ∀ i, x i=0 := by
      let c := -(f x j*r)
      have b (i) : f (plus x c v) i = 0 := by
        rw [linf]
        have d := h i
        change f x i - f x j*r*f v i=0 at d
        dsimp [c];grind
      have k := ker _ (closed x hx c) b
      have z := k a
      simp only [plus,h1,hx a ha] at z
      have ce : c=0 := by grind
      intro i
      have q := k i; simp only [plus,ce] at q;grind
    have sz : l.length = (t.erase j).length := by
      rw [List.length_erase_of_mem mem];simp at eq;omega
    obtain ⟨x,hx,hit⟩ := ih (t.erase j) hl (ht.erase _) sz g glin gm gk _ (projs y hy)
    refine ⟨_,closed x hx ((y j-f x j)*r),?_⟩
    funext i
    rw [linf]
    have z := congrFun hit i
    change f x i - f x j*r*f v i = y i - y j*r*f v i at z
    grind

theorem solvable (s : List ι) (hs : s.Nodup) (all : ∀ i, i ∈ s)
    (f : (ι → K) → (ι → K)) (lf : lin f) (zero : ∀ x, (∀ i, f x i=0) → ∀ i, x i=0)
    (y : ι → K) : ∃ x, f x=y ∧ ∀ z, f z=y → z=x := by
  have onS (x : ι → K) : onSet s x := fun i h => False.elim (h (all i))
  obtain ⟨x,_,hx⟩ := eliminate s s hs hs rfl f lf (fun a _ => onS _) (fun a _ => zero a) y (onS _)
  refine ⟨x,hx,?_⟩
  intro z hz
  have v (i) : f (plus z (-1) x) i=0 := by rw [lf,hz,hx];grind
  funext i
  have q := zero _ v i;dsimp only [plus] at q;grind
#print axioms solvable
end LinearProof
