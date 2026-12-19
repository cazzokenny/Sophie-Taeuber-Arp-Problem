import Plus.HermitianMin
open Std Lean.Grind
namespace Shape24
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false

variable {h k : H K} {x y : Col K}
def fstLine (x : Col K) := x.c=0 ∧ x.d=0
def sndLine (x : Col K) := x.a=0 ∧ x.b=0

theorem dsym (x y : Col K) : D x y=D y x := by simp only [D,N];grind
theorem apart (d : D x y=1) :
    ¬(fstLine x ∧ fstLine y) ∧ ¬(sndLine x ∧ sndLine y) := by
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,e⟩⟩
    simp only [D,N,a,b,c,e] at d;grind
  · rintro ⟨⟨a,b⟩,⟨c,e⟩⟩
    simp only [D,N,a,b,c,e] at d;grind

theorem lineLower (g : h.Reduced) (l : L x) (d : D x y=1) :
    h.s≤h.Q x ∧ (h.t≤h.Q x ∨ fstLine x) ∧ (h.r≤h.Q x ∨ fstLine x ∨ sndLine x) := by
  obtain ⟨s,t,_⟩ := g.sizes
  have p := g.1
  have n : fstLine x → sndLine x → False := by
    rintro ⟨a,b⟩ ⟨c,e⟩
    simp only [D,N,a,b,c,e] at d;grind
  have b1 := normSplit l.1 l.2.1
  have b2 := normSplit l.2.2.1 l.2.2.2
  by_cases b : fstLine x
  · have i := n b
    unfold sndLine at i
    have m : 1≤N x.a x.b := by grind
    have u := OrderedRing.mul_le_mul_of_nonneg_left m (Std.le_of_lt p)
    have e : h.Q x=h.s*N x.a x.b := by simp only [H.Q,N,b.1,b.2];grind
    exact ⟨by grind,.inr b,.inr (.inl b)⟩
  have z : N x.c x.d=1 ∨ 2≤N x.c x.d := by unfold fstLine at b;grind
  by_cases a : sndLine x
  · have u := OrderedRing.mul_le_mul_of_nonneg_left (show 1≤N x.c x.d by grind) (show 0≤h.t by grind)
    have e : h.Q x=h.t*N x.c x.d := by simp only [H.Q,N,a.1,a.2];grind
    exact ⟨by grind,.inl (by grind),.inr (.inr a)⟩
  have r : h.r≤h.Q x := by
    rcases z with r|r
    · exact unitBound g l (by unfold sndLine at a;grind) r
    exact large g r
  exact ⟨by grind,.inl (by grind),.inl r⟩

theorem threeLines {z : Col K} (g : h.Reduced) (f : k.Reduced)
    (a : L x) (b : L y) (c : L z) (i : D x y=1) (j : D x z=1) (m : D y z=1)
    (u : k.s=h.Q x) (v : k.t=h.Q y) (w : k.r=h.Q z) :
    h.s≤k.s ∧ h.t≤k.t ∧ h.r≤k.r := by
  have := lineLower g a i
  have := lineLower g b m
  have := lineLower g c ((dsym _ _).trans j)
  have := apart i;have := apart j;have := apart m
  have := f.sizes
  grind

theorem transport (a : Rel h k) :
    ∃ x y z, L x ∧ L y ∧ L z ∧ D x y=1 ∧ D x z=1 ∧ D y z=1 ∧
    k.s=h.Q x ∧ k.t=h.Q y ∧ k.r=h.Q z := by
  have step {l : H K} (p : GL l k) :
      ∃ x y z, L x ∧ L y ∧ L z ∧ D x y=1 ∧ D x z=1 ∧ D y z=1 ∧
      k.s=l.Q x ∧ k.t=l.Q y ∧ k.r=l.Q z := by
    obtain ⟨x,y,u,v,d,q⟩ := p
    refine ⟨_,_,_,u.mixed v lE,u.mixed v lF,u.mixed v lG,?_,?_,?_,?_,?_,?_⟩
    · rw [dMix,d];simp only [D,E,F,N];grind
    · rw [dMix,d];simp only [D,E,G,N];grind
    · rw [dMix,d];simp only [D,F,G,N];grind
    · rw [←qE k,q]
    · rw [←qF k,q]
    · rw [←qG k,q]
  rcases a with a|a
  · exact step a
  obtain ⟨x,y,z,b,c,f,i,j,m,u,v,w⟩ := step a
  have db (r s : Col K) : D (bar r) (bar s)=D r s := by simp only [D,N,bar];grind
  rw [qBar] at u v w
  exact ⟨_,_,_,b.barred,c.barred,f.barred,(db _ _).trans i,(db _ _).trans j,(db _ _).trans m,u,v,w⟩

theorem ordered (g : h.Reduced) (f : k.Reduced) (a : Rel h k) :
    h.s≤k.s ∧ h.t≤k.t ∧ h.r≤k.r := by
  obtain ⟨_,_,_,b,c,e,i,j,m,u,v,w⟩ := transport a
  exact threeLines g f b c e i j m u v w

theorem unique (g : h.Reduced) (f : k.Reduced) (a : Rel h k) : h=k := by
  obtain ⟨i,j,m⟩ := ordered g f a
  obtain ⟨l,o,p⟩ := ordered f g a.symm
  have s : k.s=h.s := by grind
  have t : k.t=h.t := by grind
  have u : k.u=h.u := by unfold H.r at m p;grind
  have d := a.det
  unfold H.det at d;rw [s,t,u] at d
  have v : k.v=h.v := by
    have y := g.2.2.2.1;have z := f.2.2.2.1
    by_cases e : h.v<k.v
    · have := OrderedRing.mul_lt_mul_of_pos_right e (show 0<k.v by grind)
      have := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt e) y
      grind
    by_cases e' : k.v<h.v
    · have := OrderedRing.mul_lt_mul_of_pos_right e' (show 0<h.v by grind)
      have := OrderedRing.mul_le_mul_of_nonneg_left (Std.le_of_lt e') z
      grind
    grind
  cases h;cases k;simp only [H.mk.injEq];grind
end Shape24
