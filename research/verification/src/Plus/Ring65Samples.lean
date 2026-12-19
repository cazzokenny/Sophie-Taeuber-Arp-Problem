import Plus.Ring65Interpolate
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

def Represented (n : Nat) (f : Int → Int) :=
  ∃l : List Int,l.length≤n+1 ∧ ∀x,f x=valueAt l x

theorem sampleExt {n : Nat} {f g : Int → Int} {l : List Int}
    (p : Represented n f) (q : Represented n g) (a : l.Nodup) (b : n<l.length)
    (h : ∀x∈l,f x=g x) : f=g := by
  obtain ⟨u,r,t⟩ := p;obtain ⟨v,m,w⟩ := q
  funext y;rw [t,w]
  apply agree u v l a (by omega) (by omega) _ y
  intro x k;rw [←t,←w];exact h _ k

def panel : List Int := [-10,-9,-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8,9,10]
theorem twentyOne {f g : Int → Int} (p : Represented 20 f) (q : Represented 20 g)
    (h : ∀x∈panel,f x=g x) : f=g :=
  sampleExt p q (by decide : panel.Nodup) (by decide) h

theorem leadingTest {f : Int → Int} (p : Represented 4 f)
    (h : ∀x∈([0,1,2,3,4] : List Int),f x=0) : ∀x,f x=0 := by
  have q : Represented 4 (fun _ => 0) := ⟨[],by decide,fun _ => rfl⟩
  have := sampleExt p q (by decide : ([0,1,2,3,4] : List Int).Nodup) (by decide) h
  rw [this];intro x;rfl
#print axioms twentyOne
#print axioms leadingTest

end Ring65
