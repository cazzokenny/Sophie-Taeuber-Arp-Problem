import Plus.Elimination
open Lean.Grind LinearProof
namespace Frame09
attribute [local instance 100] Semiring.natCast Ring.intCast
set_option maxHeartbeats 1100000

variable {I K : Type} [Field K]
abbrev Vec (I K : Type) := I → K
abbrev Form (I K : Type) := Vec I K → K
def Linear (f : Form I K) := ∀ (x y : Vec I K) (t : K),f (plus x t y)=f x+t*f y
def Null (L : List (Form I K)) (x : Vec I K) := ∀ f,f∈L → f x=0
def Rows (L : List (Form I K)) := ∀ f,f∈L → Linear f

theorem Null.append {L M : List (Form I K)} {x : Vec I K} :
    Null (L++M) x ↔ Null L x ∧ Null M x := by
  simp only [Null,List.mem_append];grind

theorem Rows.append {L M : List (Form I K)} (l : Rows L) (m : Rows M) : Rows (L++M) := by
  intro f h;rcases List.mem_append.mp h with u|u
  · exact l f u
  exact m f u

theorem Rows.close {L : List (Form I K)} (l : Rows L) {x y : Vec I K}
    (a : Null L x) (b : Null L y) (t : K) : Null L (plus x t y) := by
  intro f h;rw [l _ h,a f h,b f h];grind

theorem Linear.zero {f : Form I K} (h : Linear f) : f (fun _ => 0)=0 := by
  have z := h (fun _ => 0) (fun _ => 0) 1
  rw [show plus (fun _ : I => (0:K)) 1 (fun _ => 0)=(fun _ => 0) by
    funext i;unfold plus;grind] at z;grind

theorem zeroRows {L : List (Form I K)} (l : Rows L) : Null L (fun _ => 0) :=
  fun _ h => (l _ h).zero

abbrev Eqn (I K : Type) := Form I K × K

theorem assign (s : List I) (u : List (Eqn I K)) (d : s.Nodup)
    (l : u.length≤s.length) (w : ∀ p∈u,Linear p.1) :
    ∃ g : I → Eqn I K,(∀ i,Linear (g i).1) ∧ ∀ p∈u,∃ i∈s,g i=p := by
  classical
  induction u generalizing s with
  | nil =>
    exact ⟨fun _ => (fun _ => 0,0),fun _ _ _ _ => by grind,by simp⟩
  | cons p u ih =>
    cases s with
    | nil => simp at l
    | cons a r =>
      obtain ⟨n,e⟩ := List.nodup_cons.mp d
      obtain ⟨f,b,h⟩ := ih r e (by simpa using l) (fun q t => w q (by simp [t]))
      refine ⟨fun i => if i=a then p else f i,fun i => ?_,?_⟩
      · dsimp only; split
        · exact w _ (by simp)
        exact b _
      intro q v;rcases List.mem_cons.mp v with rfl|t
      · exact ⟨a,by simp,by simp⟩
      obtain ⟨i,j,k⟩ := h _ t
      have ne : i≠a := by intro z;exact n (z ▸ j)
      exact ⟨i,by simp [j],by simp [ne,k]⟩

theorem solve (s : List I) (u : List (Eqn I K)) (d : s.Nodup) (all : ∀ i,i∈s)
    (l : u.length≤s.length) (w : ∀ p∈u,Linear p.1)
    (k : ∀ x,(∀ p∈u,p.1 x=0) → ∀ i,x i=0) : ∃ x,∀ p∈u,p.1 x=p.2 := by
  obtain ⟨g,h,t⟩ := assign s u d l w
  have n (x : Vec I K) (b : ∀ i,(g i).1 x=0) : ∀ i,x i=0 := by
    apply k;intro p e;obtain ⟨i,_,rfl⟩ := t p e;exact b _
  obtain ⟨x,y,_⟩ := solvable s d all (fun x i => (g i).1 x)
    (fun u v a i => h i u v a) n (fun i => (g i).2)
  refine ⟨x,fun p e => ?_⟩
  obtain ⟨i,_,rfl⟩ := t p e
  exact congrFun y i
end Frame09
