import Plus.StepLawTorsion
open Poly Peel Gaps05 Density05 Guill05
namespace Curve05
set_option maxHeartbeats 1100000
variable {p n : Nat} {i j : Int}

def Cost (p m : Nat) := ∃ i j : Nat,
  1≤i ∧ i≤2 ∧ 1≤j ∧ j≤2 ∧ 1+i+j=m ∧ RankPos p i j

theorem rankTest (hp : IsPrime p) (lp : 11≤p) :
    (∃ m, m≤n ∧ Has p m) ↔ Threshold RankPos p n :=
  criterion hp lp (fun _ _ h => positivePoint h)

theorem costThreshold (hp : IsPrime p) (lp : 11≤p) :
    (∃ m, m≤n ∧ Has p m) ↔ (∃ m, m≤n ∧ Cost p m) := by
  rw [rankTest hp lp]
  constructor
  · rintro ⟨i,j,a,b,c,d,e,r⟩;exact ⟨_,e,i,j,a,b,c,d,rfl,r⟩
  rintro ⟨_,u,i,j,a,b,c,d,rfl,r⟩;exact ⟨i,j,a,b,c,d,u,r⟩

theorem planeMin (hp : IsPrime p) (lp : 11≤p) :
    Minimum (Has p) n ↔ Minimum (Cost p) n :=
  ⟨transport _ _ (fun _ => costThreshold hp lp),
    transport _ _ (fun _ => (costThreshold hp lp).symm)⟩

theorem boxMin (hp : IsPrime p) (lp : 19≤p) :
    Minimum (Fits p) n ↔ Minimum (Cost p) n :=
  (sameMinimum hp lp).symm.trans (planeMin hp (by omega))

def EmptySet (S : Nat → Prop) := ∀ m, ¬S m

theorem emptyEq {S T : Nat → Prop}
    (g : ∀ n, (∃ m, m≤n ∧ S m) ↔ (∃ m, m≤n ∧ T m)) :
    EmptySet S ↔ EmptySet T := by
  constructor
  · intro h m v
    obtain ⟨a,_,f⟩ := (g m).mpr ⟨m,Nat.le_refl m,v⟩
    exact h _ f
  intro h m v
  obtain ⟨a,_,f⟩ := (g m).mp ⟨m,Nat.le_refl m,v⟩
  exact h _ f

theorem planeEmpty (hp : IsPrime p) (lp : 11≤p) :
    EmptySet (Has p) ↔ EmptySet (Cost p) :=
  emptyEq (fun _ => costThreshold hp lp)

theorem boxEmpty (hp : IsPrime p) (lp : 19≤p) :
    EmptySet (Fits p) ↔ EmptySet (Cost p) :=
  (emptyEq (fun n => (inHex (n:=n) hp lp).trans (atMost hp (by omega)).symm)).trans
    (planeEmpty hp (by omega))

theorem minFormula (hp : IsPrime p) (lp : 11≤p) :
    ((∀ n, Minimum (Has p) n ↔ Minimum (Cost p) n) ∧
      (EmptySet (Has p) ↔ EmptySet (Cost p))) ∧
    (19≤p → (∀ n, Minimum (Fits p) n ↔ Minimum (Cost p) n) ∧
      (EmptySet (Fits p) ↔ EmptySet (Cost p))) :=
  ⟨⟨fun _ => planeMin hp lp,planeEmpty hp lp⟩,fun h => ⟨fun _ => boxMin hp h,boxEmpty hp h⟩⟩
#print axioms minFormula
end Curve05
