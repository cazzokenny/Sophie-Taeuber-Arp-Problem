import Plus.RailCut
open Poly Poly.Edge Contact Fork
open Two20
open Rail20
namespace Path20
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w : Int} {ps : List Box} {q C D : Box}


structure Data (p : Nat) (s k : Int) (ps : List Box) (C D : Box) : Prop where
  l : Large p
  g : EqualGrid s p ps
  e : exceptions ps=[C,D]
  cap : Caps C D k

theorem allRegular {L : List Row} {T B c : Rat} (l : Large p)
    (h : Parallel p T B c L) (d : ¬O p c) :
    O p T ∧ O p B ∧ ∀ r∈L,O p r.lo ∧ O p r.hi := by
  classical
  let f := fun x : Rat => if O p x then x else 0
  have y := congrArg (fun x : Rat => (p:Rat)*x) (h.flux f);dsimp only at y
  have a : f 1=1 := if_pos (oneO _)
  have b : f (-1)= -1 := if_pos (oneO _).neg
  rw [a,b] at y
  have g (K : List Row) (m : ∀ r∈K,r∈L) :
      ∃ n : Nat,(p:Rat)*total K (score f)=3*n ∧ n≤K.length ∧
      (n=K.length → ∀ r∈K,O p r.lo ∧ O p r.hi) := by
    induction K with
    | nil => exact ⟨0,by simp [nil],by decide,by simp⟩
    | cons r K ih =>
      rw [List.forall_mem_cons] at m
      obtain ⟨n,j,w,e⟩ := ih m.2
      obtain ⟨u,v⟩ := h.slabs _ m.1
      have o := O.shift (heights l h d _ m.1).1
      by_cases i : O p r.lo
      · have z := o.mp i
        have t : (p:Rat)*score f r=3 := by
          simp only [score,f,if_pos z,if_pos i,u];unfold Row.h at v;grind
        exact ⟨n+1,by rw [cons,Rat.natCast_add];grind,by simp [w],
          fun h => List.forall_mem_cons.mpr ⟨⟨i,z⟩,e (by simpa using h)⟩⟩
      have z := mt o.mpr i
      have t : score f r=0 := by simp [score,f,i,z];grind
      exact ⟨n,by rw [cons,t];grind,by rw [List.length_cons];omega,by rw [List.length_cons];omega⟩
  obtain ⟨n,j,w,e⟩ := g L (fun _ m => m)
  have o : O p B ↔ O p T := O.shift (distanceO l h d)
  by_cases i : O p B
  · have z := o.mp i
    have a : f T=T := if_pos z
    have b : f B=B := if_pos i
    rw [a,b] at y
    have := h.distance
    exact ⟨z,i,e (Rat.natCast_inj.mp (by grind))⟩
  have a : f T=0 := if_neg (mt o.mpr i)
  have b : f B=0 := if_neg i
  rw [a,b] at y
  have v : 3*n=2*p := Rat.natCast_inj.mp (by simp only [Rat.natCast_mul,Rat.natCast_ofNat];grind)
  have q := (Junction.cop l.prime (Junction.nondiv (n:=3) (by decide)
    (by have := l.lower;omega))).dvd_of_dvd_mul_left (show p∣3*n by rw [v];exact Nat.dvd_mul_left _ _)
  have := h.count;have := l.lower
  exact False.elim (Junction.nondiv (by omega) (by omega) q)

variable (H : Data p s k ps C D)
include H

theorem regular : Reg p s C.d ∧ Reg p s D.c ∧
    ∀ q∈ps,moves q → Reg p s q.c ∧ Reg p s q.d := by
  have d := (denominator H.l.prime H.l.lower H.g H.e).2.2.1
  obtain ⟨L,a,b⟩ := parallelGrid H.l H.g H.e (capValue H.g H.e H.cap).2
  obtain ⟨i,j,z⟩ := allRegular H.l a d
  exact ⟨i,j,fun q m h => z _ (b q m ((sortBox (H.g.ok _ m)).mpr (.inl h)) (movingScore H.g m h))⟩

theorem pole : ¬Reg p s k := by
  have d := (denominator H.l.prime H.l.lower H.g H.e).2.2.1
  rw [(capValue H.g H.e H.cap).1] at d;exact d

omit H in
theorem diff (a : Reg p s x) (b : Reg p s y) : Reg p s (x-y) :=
  (O.sub a b).change (by rw [Rat.intCast_sub];grind)

omit H in
theorem add (a : Reg p s x) (b : Reg p s y) : Reg p s (x+y) :=
  (O.add a b).change (by rw [Rat.intCast_add];grind)
end Path20
