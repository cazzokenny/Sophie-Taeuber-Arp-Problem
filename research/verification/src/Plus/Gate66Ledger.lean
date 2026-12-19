import Plus.Gate66Slices
open Poly HalfNet Net45 Ring65
namespace Gate66

/-- Each sign pattern has one weight filter and a list of exceptional inputs. -/
structure Row where
  shape : Shape
  mask : Flags
  gate : Five → Bool
  extra : List Five

def Closed (k : Nat) (t : Shape) (z : Flags) : Prop :=
  ∀(w : Five),w∈orders k → ¬ gets k t z w

def labels (l : List Row) := l.map (fun r => (r.shape,r.mask))
def reduced (k : Nat) (l : List Row) :=
  l.flatMap (fun r => ((orders k).filter r.gate).map (fun w => ((r.shape,r.mask),w)))
def exceptions (l : List Row) :=
  l.flatMap (fun r => r.extra.map (fun w => ((r.shape,r.mask),w)))

structure Report (k : Nat) (l : List Row) (size hits : Nat) : Prop where
  checked : ∀v∈labels l,Closed k v.1 v.2
  count : (reduced k l).length=size
  countExtra : (exceptions l).length=hits

variable {k a b c d : Nat} {t : Shape} {z : Flags} {f : Five → Bool} {ex : List Five}
variable {l r : List Row}
theorem one (u : Closed k t z) (g : ((orders k).filter f).length=a) (e : ex.length=b) :
    Report k [⟨t,z,f,ex⟩] a b := by
  refine ⟨?_,?_,?_⟩
  · intro v m
    have j : v=(t,z) := by simpa [labels] using m
    rw [j];exact u
  · simpa [reduced] using g
  · simpa [exceptions] using e

theorem join (u : Report k l a b) (w : Report k r c d) :
    Report k (l++r) (a+c) (b+d) := by
  refine ⟨?_,?_,?_⟩
  · intro v m
    rw [labels,List.map_append] at m
    exact (List.mem_append.mp m).elim (u.checked v) (w.checked v)
  · rw [show reduced k (l++r)=reduced k l++reduced k r by simp [reduced],
      List.length_append,u.count,w.count]
  · rw [show exceptions (l++r)=exceptions l++exceptions r by simp [exceptions],
      List.length_append,u.countExtra,w.countExtra]

def ClearTable (k : Nat) := ∀v∈residualList k,Closed k v.1 v.2
theorem reportClear (u : Report k l a b) (h : labels l=residualList k) :
    ClearTable k := by
  unfold ClearTable
  rw [←h];exact u.checked

theorem noSystem {s : Int} (u : Narrow04.Index k) (h : ClearTable k) :
    ¬ Unresolved s k := by
  rintro ⟨t,z,m,f⟩
  obtain ⟨x,y,i,j,g,e⟩ := readBranch f
  have p := (heightBounds g).1
  have w : (t,z)∈residualList k := List.mem_filter.mpr
    ⟨m,decide_eq_true (squareCases u p e)⟩
  obtain ⟨v,b,q⟩ := extractOrder e
  exact h (t,z) w v b ⟨s,x,y,i,j,g,q⟩

theorem proofOfTable {s : Int} {ps : List Box} (u : Narrow04.Index k) (h : ClearTable k)
    (g : Dissection s k ps) : NoSmall (hex s) ps ∧
      ∃n,Weave.Count s ps n ∧ 0<n ∧ 1+5*n≤k ∧
        (k=10 → n=1 ∧ ∀v w,active (hex s) (cuts (hex s) ps) v →
          active (hex s) (cuts (hex s) ps) w → Weave.Walk s ps v w) ∧
        (k=11 ∨ k=13 → n≤2) ∧ (k=17 → n≤3) :=
  conclusion u g (noSystem u h)
#print axioms proofOfTable
end Gate66
