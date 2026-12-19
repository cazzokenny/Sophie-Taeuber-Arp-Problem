import Archive
namespace Pack104
set_option maxHeartbeats 1800000

/- A mask is a checked set of keys. Merging two parts requires disjoint
masks, and each part certifies the exact length and membership relation. -/
def Counts (l : List Nat) (n b : Nat) :=
  l.length=n ∧ l.Nodup ∧ ∀i,b.testBit i=true ↔ i∈l

def census : List Nat → Option (Nat × Nat)
 | [] => some (0,0)
 | i::s =>
    match census s with
    | none => none
    | some (n,b) => if b.testBit i then none else some (n+1,(1 <<< i) ||| b)

variable {x y : List Nat} {a b n m : Nat}

theorem cons {i : Nat} (g : Counts x n b) (h : b.testBit i≠true) :
    Counts (i::x) (n+1) ((1 <<< i) ||| b) := by
  obtain ⟨k,d,w⟩ := g
  refine ⟨by simp [k],List.nodup_cons.mpr ⟨fun t => h ((w i).mpr t),d⟩,?_⟩
  intro j
  simp only [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,w,List.mem_cons,
    Bool.or_eq_true,decide_eq_true_eq]
  grind

theorem fromCensus (h : census x=some (n,b)) : Counts x n b := by
  induction x generalizing n b with
  | nil => rw [census] at h;cases h;simp [Counts]
  | cons i s ih =>
    rw [census] at h
    split at h
    · contradiction
    rename_i u v e
    split at h
    · contradiction
    cases h
    exact cons (ih e) (by assumption)

theorem separateKeys (u : Counts x n a) (v : Counts y m b) (z : a &&& b=0) :
    Counts (x++y) (n+m) (a ||| b) := by
  obtain ⟨k,r,f⟩ := u
  obtain ⟨l,s,g⟩ := v
  refine ⟨by simp [k,l],List.nodup_append.mpr ⟨r,s,?_⟩,?_⟩
  · intro i h j w eq
    subst j
    have q := congrArg (fun t : Nat => t.testBit i) z
    simp [Nat.testBit_and,(f i).mpr h,(g i).mpr w] at q
  intro i
  simp [Nat.testBit_or,f,g]

structure Certified (l : Actual) (n b : Nat) : Prop where
  safe : Correct l
  count : Counts (ids l) n b

theorem unite {l r : Actual} (u : Certified l n a) (v : Certified r m b)
    (z : a &&& b=0) : Certified (l++r) (n+m) (a ||| b) := by
  refine ⟨correctAppend u.safe v.safe,?_⟩
  rw [idsAppend]
  exact separateKeys u.count v.count z

theorem lengthOf {l : Actual} (u : Certified l n a) : l.length=n := by
  simpa [ids] using u.count.1

theorem disjointIds {l : Actual} (u : Certified l n a) : (ids l).Nodup :=
 u.count.2.1

#print axioms fromCensus
#print axioms unite
end Pack104
