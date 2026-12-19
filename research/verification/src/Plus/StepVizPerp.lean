import Plus.StepVizRank
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

variable {I J K : Type} [Field K]
structure Metric (I K : Type) [Field K] where
  B : Vec I K → Vec I K → K
  left : ∀ y,Linear (fun x => B x y)
  right : ∀ x,Linear (B x)
  sep : ∀ x,(∀ y,B x y=0) → ∀ i,x i=0

namespace Metric
variable (A : Metric I K)
theorem probes {F : List (Form I K)} (f0 : Rows F) (L : List (Form I K)) (r : Rows L) :
    ∃ P : List (Form I K),Rows P ∧ P.length≤L.length ∧
      ∀ x,Null P x → (∀ y,Null F y → Null L y → A.B x y=0) → ∀ y,Null F y → A.B x y=0 := by
  induction L with
  | nil =>
    exact ⟨[],by simp [Rows],Nat.le_refl _,fun x _ h y k => h y k (by simp [Null])⟩
  | cons f L ih =>
    obtain ⟨P,g,k,p⟩ := ih (fun a h => r a (by simp [h]))
    have l := r f (by simp)
    by_cases e : ∃ z,Null F z ∧ Null L z ∧ f z≠0
    · obtain ⟨z,zz,v,t⟩ := e
      refine ⟨(fun x => A.B x z)::P,?_,by simpa using k,?_⟩
      · intro a h;rcases List.mem_cons.mp h with rfl|m
        · exact A.left _
        exact g _ m
      intro x u b
      have a : A.B x z=0 := u (fun x => A.B x z) (by simp)
      apply p x (fun j m => u _ (by simp [m]))
      intro y yy w
      let c := -(f y)*(f z)⁻¹
      have s : Null (f::L) (plus y c z) := by
        intro j m;rcases List.mem_cons.mp m with rfl|m
        · rw [l y z c];unfold c;rw [Semiring.mul_assoc,Field.inv_mul_cancel t];grind
        have h := r j (by simp [m]);rw [h y z c,v j m,w j m];grind
      have h := b _ (f0.close yy zz c) s
      rw [A.right x y z c,a] at h;grind
    refine ⟨P,g,by simp only [List.length_cons];omega,fun x u b => p x u ?_⟩
    intro y yy w
    apply b y yy;intro j m
    rcases List.mem_cons.mp m with rfl|m
    · exact Classical.byContradiction fun t => e ⟨y,yy,w,t⟩
    exact w _ m

theorem perfect (s : List I) (d : s.Nodup) (all : ∀ i,i∈s)
    {F N : List (Form I K)} (f0 : Rows F) (n0 : Rows N)
    (nondeg : ∀ x,Null F x → (∀ y,Null F y → A.B x y=0) → ∀ i,x i=0)
    (l : F.length+2*N.length≤s.length)
    (iso : ∀ x y, Null (F++N) x → Null (F++N) y → A.B x y=0)
    (w : Vec I K) (w0 : Null F w) (h : ∀ y,Null (F++N) y → A.B w y=0) : Null (F++N) w := by
  obtain ⟨P,g,k,p⟩ := A.probes f0 N n0
  let L := F++N
  have r : Rows L := f0.append n0
  let M : List (Eqn I K) := (L.map fun a => (a,a w)) ++ P.map fun b => (b,(0:K))
  have u : M.length≤s.length := by simp only [M,L,List.length_append,List.length_map];omega
  have a : ∀ e∈M,Linear e.1 := by
    intro e v
    rcases List.mem_append.mp v with m|m <;> obtain ⟨f,t,rfl⟩ := List.mem_map.mp m
    · exact r _ t
    exact g _ t
  have n (x : Vec I K) (q : ∀ e∈M,e.1 x=0) : ∀ i,x i=0 := by
    have v : Null L x := fun f t => q _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨f,t,rfl⟩)))
    exact nondeg x (Null.append.mp v).1 (p x (fun f t => q _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨f,t,rfl⟩))))
      (fun y m b => iso _ _ v (Null.append.mpr ⟨m,b⟩)))
  obtain ⟨x,q⟩ := solve s M d all u a n
  have e (f) (t : f∈L) : f x=f w :=
    q _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨f,t,rfl⟩)))
  have v : Null L (plus x (-1) w) := by
    intro f t;rw [r _ t x w (-1),e _ t];grind
  have y : x=(fun _ => 0) := by
    apply funext
    apply nondeg x (fun f t => (e f (List.mem_append.mpr (.inl t))).trans (w0 f t))
    apply p x (fun f t => q _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨f,t,rfl⟩))))
    intro z t u'
    have m := Null.append.mpr ⟨t,u'⟩
    have b := iso _ _ v m
    rw [show A.B (plus x (-1) w) z=A.B x z+(-1)*A.B w z from A.left z _ _ _,h _ m] at b
    grind
  intro f t;rw [←e f t,y,(r _ t).zero]

end Metric
end Frame09
