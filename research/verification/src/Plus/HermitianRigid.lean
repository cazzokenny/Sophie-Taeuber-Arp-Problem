import Plus.HermitianEdge
import Plus.HermitianGrid
open Orientation.Four
open Std Lean.Grind
namespace Shape24
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
variable {h k l : H K} {a b c d e f : K}

theorem touches (p : h.Tile) :
    region h 0 (h.u+h.v) ∧ region h (h.u+h.v) 0 ∧
    region h h.s (h.t-h.u+h.v) ∧ region h (h.s-h.u+h.v) h.t := by
  unfold region
  unfold H.Tile H.Pos at p;grind

theorem translated (p : h.Tile) (q : k.Tile) (m : Match h k 1 0 0 1) : h=k := by
  obtain ⟨_,e,f,r⟩ := m
  have s (x y : K) : region h x y ↔ region k (x+e) (y+f) := by
    rw [r,show 1*x+0*y+e=x+e by grind,show 0*x+1*y+f=y+f by grind]
  have t (x y : K) : region k x y ↔ region h (x-e) (y-f) := by
    rw [s,show x-e+e=x by grind,show y-f+f=y by grind]
  obtain ⟨x,y,i,j⟩ := touches p
  obtain ⟨u,v,a,b⟩ := touches q
  rw [s] at x y i j
  rw [t] at u v a b
  unfold region at x y i j u v a b
  cases h;cases k;simp only [H.mk.injEq];grind

theorem recast {i j u v : K} (m : Match h k i j u v) (g : i=a) (r : j=b) (s : u=c) (t : v=d) : Match h k a b c d := by rw [←g,←r,←s,←t];exact m

theorem horizontal (p : h.Tile) (q : k.Tile) (m : Match h k 1 0 c d) : Cong h k := by
  have g := gram m.1
  have w : 2*c+d=1 := by grind
  have f : d^2=1 := by
    have := congrArg (fun t : K => t^2) w
    dsimp only at this;grind
  rcases squareOne f with l|l
  · have u : c=0 := by grind
    subst c;subst d;rw [translated p q m];exact .refl _
  have u : c=1 := by grind
  subst c;subst d
  have y := (((m.trans (stMap _)).trans (trMap _)).trans (stMap _)).trans (halfMap _)
  have b : Match h k.swap.third.swap.conj 1 0 0 1 := by
    apply recast y <;> grind
  have t := translated p q.st.tr.st.half b
  rw [t]
  exact ((Cong.st k).trans ((Cong.tr _).trans ((Cong.st _).trans (.half _)))).symm

theorem along (p : h.Tile) (q : k.Tile) (m : Match h k a 0 c d) : Cong h k := by
  have g := gram m.1
  rcases squareOne (show a^2=1 by grind) with l|l
  · subst a;exact horizontal p q m
  subst a
  have y := m.trans (halfMap _)
  have b : Match h k.conj 1 0 (-c) (-d) := by
    apply recast y <;> grind
  exact (horizontal p q.half b).trans (Cong.half k).symm

theorem straight (p : h.Reduced) (q : k.Tile) (r : Rigid h k) : Cong h k := by
  obtain ⟨a,b,c,d,m⟩ := r
  rcases axis p m with z|z|z
  · subst a
    have y : Match h k.swap b 0 d c := by
      have := m.trans (stMap _)
      apply recast this <;> grind
    exact (along p.tile q.st y).trans (Cong.st _).symm
  · subst b;exact along p.tile q m
  have y : Match h k.third a 0 c (-c-d) := by
    have := m.trans (trMap _)
    apply recast this <;> grind
  exact (along p.tile q.tr y).trans (Cong.tr _).symm

theorem rigidClassification (p : h.Tile) (q : k.Tile) : Rigid h k ↔ Rel h k := by
  rw [←classification p q]
  refine ⟨?_,Cong.rigid⟩
  intro r
  obtain ⟨_,b,g⟩ := turnOrder p
  exact b.trans (straight g q (b.rigid.symm.trans r))

theorem dictionary (lub : completeOrder K) :
    (∀ h k : H K,h.Tile → k.Tile → (Rigid h k ↔ Rel h k)) ∧
    ∀ h : H K,h.Pos → ∃ k, Rel h k ∧ k.Tile ∧ k.Reduced :=
  ⟨fun _ _ p q => rigidClassification p q,fun _ p => represents lub p⟩
#print axioms dictionary
end Shape24
