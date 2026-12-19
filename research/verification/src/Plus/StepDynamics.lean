import Plus.StepIteration
open Poly Peel Gaps05 Density05 Guill05
namespace Curve05
set_option maxHeartbeats 1200000
variable {X Y : Rat} {p n : Nat} {i j : Int}

def Repeats (A B X : Rat) :=
  ∃ k n : Nat, 0<n ∧ iter A B X (k+n)=iter A B X k

theorem noRepeat (h : Parameters p i j) (f : On (left p i) (right p i j) X Y) (u : Y≠0) :
    ¬Repeats (left p i) (right p i j) X := by
  obtain ⟨x,y,z,r,w⟩ := fromOrdinary h f u
  obtain ⟨a,b,c,t,g,e⟩ := gridOfRun h r
  have e1 : iter (left p i) (right p i j) X 1=coord a t^2 := by rw [e,w];rfl
  let I := 6*i*p
  let J := 6*(i+j)*p
  have shift (m : Nat) : iter (left p i) (right p i j) X (m+1)=iter I J (coord a t^2) m := by
    rw [Nat.add_comm m 1,addition,e1]
    simp only [I,J,Rat.intCast_mul,Rat.intCast_add,Rat.intCast_ofNat,Rat.intCast_natCast,left,right]
  rintro ⟨k,n,lp,d⟩
  have eq : iter (left p i) (right p i j) X (k+n+1)=iter (left p i) (right p i j) X (k+1) :=
    congrArg (twice (left p i) (right p i j)) d
  obtain ⟨a',b',c',t',q,_,v⟩ := iterGrid g k
  rw [shift,shift,addition] at eq
  change iter I J (coord a t^2) k=_ at v
  rw [v] at eq
  exact noReturn q lp eq

theorem repeatsIff (h : Parameters p i j) (f : On (left p i) (right p i j) X Y) :
    Repeats (left p i) (right p i j) X ↔ Y=0 := by
  constructor
  · intro r;exact Classical.byContradiction (fun u => noRepeat h f u r)
  intro e
  have a : twice (left p i) (right p i j) X=0 := by
    unfold twice;rw [←f,e,show (4:Rat)*0^2=0 by grind];simp [Rat.div_def]
  exact ⟨1,1,by decide,by simp [iter,a];simp [twice,Rat.div_def]⟩

def Threshold (R : Nat → Int → Int → Prop) (p n : Nat) :=
  ∃ i j : Nat, 1≤i ∧ i≤2 ∧ 1≤j ∧ j≤2 ∧ 1+i+j≤n ∧ R p i j

theorem criterion {R : Nat → Int → Int → Prop} (hp : IsPrime p) (lp : 11≤p)
    (test : ∀ i j, Parameters p i j → (R p i j ↔ Ordinary p i j)) :
    (∃ m, m≤n ∧ Has p m) ↔ Threshold R p n := by
  rw [atMost hp lp]
  constructor
  · rintro ⟨i,j,a,b,c,d,k,q⟩
    have h : Parameters p i j := ⟨hp,lp,by omega,by omega,by omega,by omega⟩
    exact ⟨i,j,a,b,c,d,k,(test _ _ h).mpr ((pointIff h).mpr q)⟩
  rintro ⟨i,j,a,b,c,d,k,q⟩
  have h : Parameters p i j := ⟨hp,lp,by omega,by omega,by omega,by omega⟩
  exact ⟨i,j,a,b,c,d,k,(pointIff h).mp ((test _ _ h).mp q)⟩

theorem pointThreshold (hp : IsPrime p) (lp : 11≤p) :
    (∃ m, m≤n ∧ Has p m) ↔ Threshold Ordinary p n :=
  criterion hp lp (fun _ _ _ => Iff.rfl)
end Curve05
