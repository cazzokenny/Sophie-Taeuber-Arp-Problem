import Poly.Frame
namespace Poly.Frame
set_option maxHeartbeats 24000000
set_option maxRecDepth 16384
def xs : List Nat := [0,211200,563200,739200,950400,1386000,1478400,1894200,1971200,2587200,3049200,3482325,4011700,4435200]
def ys : List Nat := [0,211680,446880,715680,1102752,1618848,2328480,2651040,2772000,3511200,3880800,4102560,4435200]
abbrev Edge := Nat × Nat
def labels (v : List Nat) (i j : Nat) (e : Edge) : Bool :=
  v[e.1]? == some i && v[e.2]? == some j
def atTile (p : Rect) (s : Edge × Edge) : Bool :=
  labels xs p.1 (p.1+oct p) s.1 && labels ys p.2.1 (p.2.1+height p) s.2
theorem incidence : xs.length = 14 ∧ ys.length = 13 ∧
    xs.Pairwise (· < ·) ∧ ys.Pairwise (· < ·) ∧
    hEdge.length = 25 ∧ vEdge.length = 25 ∧ hEdge.Nodup ∧ vEdge.Nodup ∧
    hEdge.head? = some (0,13) ∧ vEdge.head? = some (12,0) ∧
    (coords.zip (hEdge.tail.zip vEdge.tail)).all (fun (p,s) => atTile p s) = true :=
  by decide +kernel

/-- Reachability in the undirected incidence graph with two labels removed. -/
inductive Reach (E : List Edge) (a b r : Nat) : Nat → Prop where
 | first (h : r ≠ a ∧ r ≠ b) : Reach E a b r r
 | next {s t} (h : Reach E a b r s) (g : (s,t) ∈ E ∨ (t,s) ∈ E)
     (ok : t ≠ a ∧ t ≠ b) : Reach E a b r t
def sweep (a b : Nat) (S : List Nat) : List Edge → List Nat
  | [] => S
  | (i,j)::es =>
    let U := if i ∈ S ∧ j ∉ S ∧ j ≠ a ∧ j ≠ b then j::S
      else if j ∈ S ∧ i ∉ S ∧ i ≠ a ∧ i ≠ b then i::S else S
    sweep a b U es
theorem sweep_sound {E : List Edge} {a b r : Nat} (es : List Edge)
    (sub : es ⊆ E) (S : List Nat) (h : ∀ i ∈ S, Reach E a b r i) :
    ∀ i ∈ sweep a b S es, Reach E a b r i := by
  induction es generalizing S with
  | nil => exact h
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    have hx : (x,y) ∈ E := sub (by simp)
    rw [sweep]
    apply ih (fun i hi => sub (List.mem_cons_of_mem _ hi))
    dsimp
    split
    · rename_i v
      exact List.forall_mem_cons.mpr ⟨.next (h _ v.1) (.inl hx) v.2.2,h⟩
    · split
      · rename_i v
        exact List.forall_mem_cons.mpr ⟨.next (h _ v.1) (.inr hx) v.2.2,h⟩
      · exact h

def rounds (E : List Edge) (a b r : Nat) : Nat → List Nat
 | 0 => [r]
 | n+1 => sweep a b (rounds E a b r n) E
theorem rounds_sound {E : List Edge} {a b r : Nat} (n : Nat) (h : r ≠ a ∧ r ≠ b) :
    ∀ i ∈ rounds E a b r n, Reach E a b r i := by
  induction n with
  | zero => simpa [rounds] using (Reach.first (E:=E) h)
  | succ n ih => exact sweep_sound E (fun _ hi => hi) _ ih
def start (a b : Nat) := if a ≠ 0 then 0 else if b ≠ 1 then 1 else 2
def survives (n : Nat) (E : List Edge) (a b : Nat) : Bool :=
  let R := rounds E a b (start a b) 7
  (List.range n).all fun i => i == a || i == b || R.contains i
def deletionTest (n : Nat) (E : List Edge) : Bool :=
  (List.range n).all fun a => (List.range n).all fun b => b ≤ a || survives n E a b
theorem passedX : deletionTest 14 hEdge = true := by decide +kernel
theorem passedY : deletionTest 13 vEdge = true := by decide +kernel
theorem connected {n : Nat} {E : List Edge} (he : deletionTest n E = true)
    (a b : Nat) (hab : a < b) (hb : b < n) (i : Nat) (hi : i < n)
    (ia : i ≠ a) (ib : i ≠ b) : Reach E a b (start a b) i := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp he a (List.mem_range.mpr (by omega))) b (List.mem_range.mpr hb)
  have g : survives n E a b = true := by simpa [Nat.not_le.mpr hab] using t
  unfold survives at g
  have u := List.all_eq_true.mp g i (List.mem_range.mpr hi)
  have init : start a b ≠ a ∧ start a b ≠ b := by
    unfold start
    split
    · omega
    · split <;> omega
  apply rounds_sound 7 init
  simpa [ia,ib] using u
#print axioms incidence
#print axioms passedX
#print axioms passedY
#print axioms connected
end Poly.Frame
