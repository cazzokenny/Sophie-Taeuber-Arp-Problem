import Plus.Ring65Prices
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

abbrev Work := (Shape × Flags) × Five
def table (k : Nat) : List Work :=
  (residualList k).flatMap (fun q => (orders k).map (fun w => (q,w)))

theorem tableMem {q : Shape × Flags} {w : Five} :
    (q,w)∈table k ↔ q∈residualList k ∧ w∈orders k := by
  simp only [table,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨t,m,v,h,rfl,rfl⟩;exact ⟨m,h⟩
  rintro ⟨m,h⟩;exact ⟨q,m,w,h,rfl,rfl⟩

theorem tableSize (k : Nat) : (table k).length=batches residualList k := by
  unfold table batches
  generalize residualList k=l
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.add_mul,Nat.add_comm]

theorem tableTotal :
    (table 10).length+(table 11).length+(table 13).length+(table 17).length=170159 := by
  simp only [tableSize]
  exact residualVolume

theorem tableUnique (k : Nat) : (table k).Nodup := by
  have nd : (residualList k).Nodup := List.Pairwise.filter _ (List.Pairwise.filter _ distinct)
  unfold table List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro v _
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun _ _ t e => t (Prod.mk.inj e).2) (orderUnique k)
  apply List.Pairwise.imp_of_mem _ nd
  simp only [List.mem_map]
  rintro i j _ _ n _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩ h
  exact n (Prod.mk.inj h).1

def Covered (k : Nat) (r : Work) :=
  let t := r.1.1
  let z := r.1.2
  let w := r.2
  ∀m n X Y : Int,0<n → 0<m → m<2*n →
    let s := sideH k m n
    let c := rightH k t w.center m n X
    let d := topH k m Y
    (evaluateFive t z s X Y c d).assign s k w →
      ∃v∈candidates,matchesRow v k t z s X Y c d

theorem coversHeight (u : Narrow04.Index k) (h : ∀r∈table k,Covered k r) :
    HeightTable k := by
  intro t z j i a b m n X Y v w r e
  have l : 0<(k:Int) := by have := (indexFactor u).1.1;omega
  have p : 0<sideH k m n :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) l) w) v
  obtain ⟨q,mq,f⟩ := extractOrder e
  have y := firstWeight f p
  subst i
  exact h ((t,z),q) (tableMem.mpr ⟨j,mq⟩) m n X Y v w r f

/-- All the external arithmetic obligations are individual instances
of Covered. The size and uniqueness of this list are kernel-checked. -/
theorem finiteReduction (u : Narrow04.Index k) (g : Dissection s k ps)
    (h : ∀r∈table k,Covered k r) : NoSmall (hex s) ps ∧
      ∃n,Weave.Count s ps n ∧ 0<n ∧ 1+5*n≤k ∧
        (k=10 → n=1 ∧ ∀v w,active (hex s) (cuts (hex s) ps) v →
          active (hex s) (cuts (hex s) ps) w → Weave.Walk s ps v w) ∧
        (k=11 ∨ k=13 → n≤2) ∧ (k=17 → n≤3) :=
  weightedConclusion u g (coversHeight u h)
#print axioms tableTotal
#print axioms tableUnique
#print axioms finiteReduction

end Ring65
