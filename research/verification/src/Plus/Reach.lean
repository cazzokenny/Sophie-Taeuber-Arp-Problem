import Plus.Contacts
open Poly
namespace Contact
set_option maxHeartbeats 1200000
inductive Walk (es : List Seam) (keep : Seam → Prop) (start : Nat) : Nat → Prop
  | here : Walk es keep start start
  | forward (e : Seam) (w : e∈es) (k : keep e) (u : Walk es keep start e.l) : Walk es keep start e.r
  | backward (e : Seam) (w : e∈es) (k : keep e) (u : Walk es keep start e.r) : Walk es keep start e.l

variable {p k : Nat} {es : List Seam} {keep : Seam → Prop}
theorem selected (P : Nat → Prop) (k : Nat) :
    ∃ xs, Selection k xs ∧ ∀ i, i∈xs ↔ i<k ∧ P i := by
  classical
  induction k with
  | zero => exact ⟨[],⟨by simp,by simp⟩,by simp⟩
  | succ n ih =>
    obtain ⟨xs,⟨u,v⟩,e⟩ := ih
    by_cases g : P n
    · refine ⟨n::xs,⟨List.nodup_cons.mpr ⟨by rw [e];omega,u⟩,?_⟩,?_⟩
      · intro i h;rw [List.mem_cons,e] at h;omega
      intro i;rw [List.mem_cons,e];grind
    · refine ⟨xs,⟨u,fun i h => Nat.lt_succ_of_lt (v i h)⟩,?_⟩
      intro i;rw [e];grind

theorem walks (c : connected k es keep) (inside : ∀ e∈es, keep e → e.l<k ∧ e.r<k)
    (i j : Nat) (u : i<k) (v : j<k) : Walk es keep i j := by
  obtain ⟨xs,w,m⟩ := selected (Walk es keep i) k
  have h : Closed es keep xs := by
    intro e z l
    obtain ⟨a,b⟩ := inside e z l
    rw [m,m]
    exact ⟨fun t => ⟨b,.forward e z l t.2⟩, fun t => ⟨a,.backward e z l t.2⟩⟩
  have a := (m i).mpr ⟨u,.here⟩
  have nj : j∈xs := by
    by_cases y : j∈xs
    · exact y
    have b := lengthBound (xs:=j::xs) (k:=k) ⟨List.nodup_cons.mpr ⟨y,w.1⟩,
      by intro t l;rw [List.mem_cons] at l;rcases l with rfl|l;exact v;exact w.2 _ l⟩
    have := c xs w h
    have := List.length_pos_of_mem a
    rw [List.length_cons] at b;omega
  exact ((m j).mp nj).2

theorem sparseWalk (hp : IsPrime p) (gt : 3<p) (g : Plan p es) (i j : Nat) (u : i<p) (v : j<p) :
    Walk es (thin p) i j := walks (refined hp gt g) (fun _ _ e => ⟨e.1,e.2.1⟩) i j u v

theorem deepWalk (hp : IsPrime p) (gt : 3<p) (g : Plan p es) (i j : Nat) (u : i<p) (v : j<p) :
    Walk es (deep p p 0) i j := walks (connectedDeep hp gt g) (fun _ _ e => ⟨e.1,e.2.1⟩) i j u v

theorem product (a b : Point) (e : line a b) :
    (b.x=a.x ∧ det a b=a.x*(b.y-a.y)) ∨
    (b.y=a.y ∧ det a b=a.y*(a.x-b.x)) ∨
    (b.z=a.z ∧ det a b=a.z*(b.y-a.y)) := by
  unfold line Point.z at e
  unfold det Point.z
  rcases e with t|t|t
  · exact .inl ⟨t,by rw [t];grind⟩
  · exact .inr (.inl ⟨t,by rw [t];grind⟩)
  · exact .inr (.inr ⟨t,by have := congrArg (fun u => u*a.y) t;dsimp only at this;grind⟩)
#print axioms sparseWalk
#print axioms deepWalk
end Contact
