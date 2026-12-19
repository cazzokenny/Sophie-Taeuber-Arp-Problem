import Plus.StepPathResult
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Weave
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}

/-- A direct description of a junction in the unit interface. -/
def Triple (s : Int) (ps : List Box) (v : V) :=
  ∃ a b d, cuts (hex s) ps v a ∧ cuts (hex s) ps v b ∧ cuts (hex s) ps v d ∧
    a≠b ∧ b≠d ∧ a≠d

def Stop (s : Int) (ps : List Box) (v : V) := ¬Deep (hex s) v ∨ Triple s ps v
def Node (s : Int) (ps : List Box) (v : V) := Deep (hex s) v ∧ Triple s ps v

theorem reverseStep (v : V) (d : D) : step (step v d) (rev d)=v := by
  cases d <;> simp [step,rev]

theorem along (v : V) (d : D) : toward v d (step v d) := by
  cases d <;> simp [step,toward,V.z] <;> omega

theorem afterStep (h : toward v d w) : ahead (step v d) d w := by
  cases w; cases d <;> simp only [step,ahead,toward,V.mk.injEq,V.z] at * <;> omega

theorem advance (h : toward v d w) (g : ahead w d x) : toward v d x := by
  rcases g with rfl|t
  · exact h
  cases d <;> simp only [toward] at * <;> omega

theorem reach (h : ahead v d w) (g : toward w d x) : toward v d x := by
  rcases h with rfl|t
  · exact g
  exact advance t (.inr g)

theorem transit (h : ahead v d w) (g : ahead w d x) : ahead v d x := by
  rcases h with rfl|t
  · exact g
  exact .inr (advance t g)

theorem before (h : toward v d x) (g : toward w d x) : ahead v d w ∨ toward w d v := by
  cases v;cases w;cases d <;> simp only [ahead,V.mk.injEq,toward,V.z] at * <;> omega

theorem cutBack (g : Division (hex s) ps) (a : cuts (hex s) ps v d) :
    cuts (hex s) ps (step v d) (rev d) := by
  refine ⟨?_,fun h => a.2 (back g.localGate h)⟩
  rw [both,(atOther v d).1,(atOther v d).2];exact a.1.symm

theorem limits (a : both (hex s) v d) :
    touch (hex s) v ∧ orderAlong d v<s ∧ (Deep (hex s) v ∨ Deep (hex s) (step v d)) := by
  cases d <;> simp only [both,hex,Deep,A,B,nxt,rev,Box.has,touch,step,V.z,orderAlong] at * <;> omega

theorem outgoing (g : Division (hex s) ps) (u : Deep (hex s) v)
    (a : cuts (hex s) ps v d) : star (cuts (hex s) ps v) := by
  have h (i : D) : cuts (hex s) ps v i ∨ cuts (hex s) ps v (nxt i) ∨
      cuts (hex s) ps v (nxt (nxt i)) := by
    apply Classical.byContradiction;intro n
    have w (j : D) (t : ¬cuts (hex s) ps v j) : gate ps v j :=
      Classical.byContradiction (fun b => t ⟨allGates u j,b⟩)
    exact a.2 (g.localGate.fill v i (w _ (fun x => n (.inl x))) (w _ (fun x => n (.inr (.inl x))))
      (w _ (fun x => n (.inr (.inr x)))) d)
  have i := h E;have j := h N;have k := h L;have l := h W;have m := h S;have n := h R
  simp only [nxt] at i j k l m n;unfold star;grind

theorem forced (g : Division (hex s) ps) (u : ¬Stop s ps v) (a : cuts (hex s) ps v d) :
    cuts (hex s) ps v (rev d) := by
  have b : Deep (hex s) v := Classical.byContradiction (fun k => u (.inl k))
  have pair (i : D) (p : cuts (hex s) ps v i) (q : cuts (hex s) ps v (rev i)) :
      cuts (hex s) ps v (rev d) := by
    by_cases e : i=d
    · exact e ▸ q
    by_cases f : rev i=d
    · rw [←f,flipDir];exact p
    exact (u (.inr ⟨i,rev i,d,p,q,a,anti i,f,e⟩)).elim
  rcases outgoing g b a with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q,r⟩|⟨p,q,r⟩
  · exact pair E p q
  · exact pair N p q
  · exact pair L p q
  · exact (u (.inr ⟨E,L,S,p,q,r,by decide,by decide,by decide⟩)).elim
  exact (u (.inr ⟨W,R,N,p,q,r,by decide,by decide,by decide⟩)).elim

theorem onlyDir (g : Division (hex s) ps) (u : ¬Stop s ps v)
    (a : cuts (hex s) ps v d) (h : cuts (hex s) ps v i) : i=d ∨ i=rev d := by
  apply Classical.byContradiction;intro n
  exact u (.inr ⟨i,d,rev d,h,a,forced g u a,fun f => n (.inl f),anti _,fun f => n (.inr f)⟩)

end Weave
