import Plus.HermitianFinite
open Orientation.Four
open Std Lean.Grind
namespace Shape24
set_option maxHeartbeats 2500000
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast Ring.intCast
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false

variable {h k : H K}
theorem choiceMin (l : List K) (p : K → Prop) (t : ∃ x,x∈l ∧ p x) :
    ∃ x, p x ∧ ∀ y,y∈l → p y → x≤y := by
  induction l with
  | nil => obtain ⟨_,a,_⟩ := t;simp at a
  | cons a l ih =>
    by_cases b : ∃ x,x∈l ∧ p x
    · obtain ⟨x,u,f⟩ := ih b
      by_cases c : p a ∧ a≤x
      · refine ⟨a,c.1,?_⟩
        intro y j r
        rcases List.mem_cons.mp j with e|e
        · grind
        exact Std.le_trans c.2 (f _ e r)
      refine ⟨x,u,?_⟩
      intro y j r
      rcases List.mem_cons.mp j with e|e
      · grind
      exact f _ e r
    obtain ⟨x,i,j⟩ := t
    have f (y) (m : y∈a::l) (v : p y) : y=a := by
      rcases List.mem_cons.mp m with e|e
      · exact e
      exact False.elim (b ⟨_,e,v⟩)
    refine ⟨x,j,?_⟩
    intro y m v
    rw [f x i j,f y m v];grind

def H.tr (h : H K) := h.s+h.t
def best (h : H K) := ∀ k,Rel h k → h.tr≤k.tr
theorem minimum (lub : completeOrder K) (p : h.Pos) : ∃ k, Rel h k ∧ best k := by
  obtain ⟨l,i⟩ := finiteCols lub p h.tr
  let ts := l.flatMap fun x => l.map fun y => h.Q x+h.Q y
  let P := fun t => ∃ k,Rel h k ∧ t=k.tr
  have b (k : H K) (a : Rel h k) (m : k.tr≤h.tr) : k.tr∈ts := by
    obtain ⟨x,y,_,u,v,_,_,_,_,f,g,_⟩ := transport a
    have := normal p x;have := normal p y
    change k.s+k.t≤h.tr at m
    exact List.mem_flatMap.mpr ⟨_,i x u (by grind), List.mem_map.mpr ⟨_,i y v (by grind),
      by unfold H.tr;grind⟩⟩
  have r := b h (Rel.refl h) (by grind)
  obtain ⟨_,⟨k,a,rfl⟩,f⟩ := choiceMin ts P ⟨h.tr,r,h,Rel.refl _,rfl⟩
  refine ⟨k,a,?_⟩
  intro w d
  by_cases j : w.tr≤h.tr
  · exact f _ (b w (a.trans d) j) ⟨_,a.trans d,rfl⟩
  have := f _ r ⟨_,Rel.refl _,rfl⟩;grind

theorem best.change (p : best h) (a : Rel h k) (t : h.tr=k.tr) : best k := by
  intro j i
  rw [←t];exact p _ (a.trans i)
def H.spin (h : H K) : H K := ⟨h.s,h.t,-h.v,h.u⟩
def H.negB (h : H K) : H K := ⟨h.s,h.t,-h.u,-h.v⟩
theorem spin (h : H K) : Rel h h.spin := by
  left
  refine ⟨E,⟨0,0,0,1⟩,lE,⟨z0,z0,z0,z1⟩,by simp only [D,E,N];grind,?_⟩
  intro z;simp only [H.spin,H.Q,mix,E,N];grind
theorem negate (h : H K) : Rel h h.negB := by
  left
  refine ⟨E,⟨0,0,-1,0⟩,lE,⟨z0,z0,z1.neg,z0⟩,by simp only [D,E,N];grind,?_⟩
  intro z;simp only [H.negB,H.Q,mix,E,N];grind
theorem boundU (p : best h) : 2*h.u≤h.s := by
  have := p _ (Cong.tr h).rel
  simp only [H.tr,H.third,H.r] at this;grind

theorem normalForm (p : h.Pos) (b : best h) : ∃ k, Rel h k ∧ k.Reduced := by
  have step : ∃ k, Rel h k ∧ best k ∧ 0<k.s ∧ k.s≤k.t := by
    by_cases g : h.s≤h.t
    · exact ⟨h,Rel.refl _,b,p.1,g⟩
    have j := (Cong.st h).rel
    exact ⟨h.swap,j,b.change j (by simp only [H.swap,H.tr];grind),posT p,by simp only [H.swap];grind⟩
  obtain ⟨l,u,z,s,t⟩ := step
  have first : ∃ k, Rel l k ∧ k.s=l.s ∧ k.t=l.t ∧ 0≤k.u := by
    by_cases a : 0≤l.u
    · exact ⟨l,Rel.refl _,rfl,rfl,a⟩
    exact ⟨_,negate l,rfl,rfl,by simp only [H.negB];grind⟩
  obtain ⟨m,f,g,j,o⟩ := first
  have second : ∃ k, Rel m k ∧ k.s=m.s ∧ k.t=m.t ∧ 0≤k.u ∧ 0≤k.v := by
    by_cases a : 0≤m.v
    · exact ⟨m,Rel.refl _,rfl,rfl,o,a⟩
    exact ⟨_,Rel.bar m,rfl,rfl,o,by simp only [H.conj];grind⟩
  obtain ⟨n,c,d,e,r,y⟩ := second
  have final : ∃ k, Rel n k ∧ k.s=n.s ∧ k.t=n.t ∧ 0≤k.v ∧ k.v≤k.u := by
    by_cases a : n.v≤n.u
    · exact ⟨n,Rel.refl _,rfl,rfl,y,a⟩
    exact ⟨_,(Rel.bar n).trans (spin _),rfl,rfl,r,by simp only [H.conj,H.spin];grind⟩
  obtain ⟨k,i,a1,a2,a3,a4⟩ := final
  have v := (f.trans c).trans i
  have q := boundU (z.change v (by unfold H.tr;grind))
  exact ⟨_,u.trans v,by unfold H.Reduced;grind⟩

theorem represents (lub : completeOrder K) (p : h.Pos) :
    ∃ k, Rel h k ∧ k.Tile ∧ k.Reduced := by
  obtain ⟨j,u,v⟩ := minimum lub p
  obtain ⟨k,r,s⟩ := normalForm (u.pos p) v
  exact ⟨_,u.trans r,s.tile,s⟩
#print axioms classification
#print axioms represents
end Shape24
