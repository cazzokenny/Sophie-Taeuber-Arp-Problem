import Plus.CrownTrace
namespace Count15
open Narrow Patch15 Strip
set_option maxHeartbeats 2700000
set_option linter.unusedSectionVars false
variable {p : Nat} {k R W L x y w m A r i j z a b s t : Int} {ps qs ts : List Key}

def Hit (A w : Int) : Prop :=
  (∃ s t j : Int, 0<s ∧ s<w ∧ 0<t ∧ 1≤j ∧ j≤2 ∧
      (w-s)*t=A ∧ s*(s+2*t)=2*j*A) ∨
  (∃ v r i j : Int, 0<v ∧ v<w ∧ 1≤i ∧ i≤2 ∧ 1≤j ∧ j≤2 ∧
      v*(2*r-v)=2*i*A ∧ w*(2*r-w)=2*(i+j)*A)

theorem LastY.natural (g : LastY A w m ts) : JunctionAt A w m := by
  cases g with
  | fork l r b a c d e f => exact ⟨_,_,_,_,l,r,b,a,c,d,e,f⟩

theorem LastY.detect (g : LastY A w m ts) (d : ts.Nodup) : Hit A w ∧ 3≤m := by
  cases g with
  | @fork s t i j xs ys us l r b a c h e f P Q u v =>
    have D := List.nodup_append.mp (List.nodup_append.mp d).1
    obtain ⟨E,one⟩ := restriction P D.1
    have := atMostTwo Q D.2.1
    rw [one] at u
    simp at u
    exact ⟨.inl ⟨s,t,j,l,r,b,c,by omega,E,f⟩,by omega⟩

theorem trapSide {m r : Int} {ts : List Key} (f : Frame p k R W L) (l : w≤W)
    (g : Once (L*p) (.trap w r) m ts) (d : ts.Nodup) :
    Key.trap w∈ts ∨ Hit (L*p) w := by
  cases g with
  | peel _ _ _ _ _ q => exact .inl (List.mem_append_right _ (restriction q).1)
  | keep _ b _ _ G _ =>
    rcases trapSide f l G (List.nodup_append.mp d).1 with r|r
    · exact .inl (List.mem_append_left _ r)
    exact .inr r
  | base i j a b e f n o P Q =>
    have v := atMostTwo P (List.nodup_append.mp d).1
    have u := atMostTwo Q (List.nodup_append.mp d).2.1
    exact .inr (.inr ⟨_,_,_,_,a,b,i,by omega,j,by omega,e,f⟩)
  | trapY h => exact .inr (h.detect d).1
  | slope g => exact False.elim (f.noSloping l g)
termination_by m.toNat
decreasing_by omega

theorem short (f : Frame p k R W L) (h : x≤W) (u : 0<x) : x^2<2*(L*p) := by
  have t := f.thin.1
  have a := Int.mul_le_mul_of_nonneg_left h (show 0≤x by omega)
  have b := Int.mul_le_mul_of_nonneg_right h (show 0≤W by omega)
  grind

theorem backwards (f : Frame p k R W L) (h : x≤W) (u : 0<x)
    (l : 0<s) (b : 0<t) (q : s+t≤x)
    (c : 0<j) (e : s*(s+2*t)=2*j*(L*p)) : False := by
  have v := short f h u
  have h1 := Int.mul_pos b b
  have h2 := Int.mul_le_mul_of_nonneg_left q (show 0≤s+t by omega)
  have h3 := Int.mul_le_mul_of_nonneg_right q (show 0≤x by omega)
  have h4 := Int.mul_le_mul_of_nonneg_right (show 1≤j by omega) (show 0≤L*p by
    exact Int.mul_nonneg (by have := f.light;omega) (by omega))
  grind

theorem diagonal (f : Frame p k R W L) (u : 0<x) (h : x≤W)
    (l : w=x ∨ w=y) (v : w≤x) (o : w≤y)
    (a : 0<i) (b : 0<j) (e : x*y=(i+j)*(L*p)) (d : (ps++qs).Nodup)
    (g : Once (L*p) (.trap w r) i ps) (q : Free (L*p) (.trap w z) qs) :
    Hit (L*p) x := by
  have wx : w=x := by
    rcases l with t|t
    · exact t
    have := short f h u
    have := Int.mul_le_mul_of_nonneg_left (show y≤x by omega) (show 0≤x by omega)
    have := Int.mul_le_mul_of_nonneg_right (show 2≤i+j by omega)
      (Int.mul_nonneg (show 0≤L by have := f.light;omega) (show 0≤(p:Int) by omega))
    grind
  subst w
  have t := List.nodup_append.mp d
  rcases trapSide f h g t.1 with v|v
  · exact False.elim (t.2.2 _ v _ (restriction q).1 rfl)
  exact v
end Count15
