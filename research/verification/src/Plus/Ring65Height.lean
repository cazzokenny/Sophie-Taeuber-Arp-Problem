import Plus.Ring65Scale
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

variable {t : Shape} {a b c d g : Int} {mask : Flags} {i₀ : Nat}
def sideH (k : Nat) (m n : Int) := 2*(k:Int)*m*n
def rightH (k : Nat) (t : Shape) (i : Nat) (m n x : Int) :=
  x+6*(i:Int)*n^2-delta t*k*m^2
def topH (k : Nat) (m y : Int) := y+2*(k:Int)*m^2

theorem substitute (f : Fee s k i₀ ((2*(c-a)+delta t*(d-b))*(d-b)))
    (e : equations k t mask s a b c d) :
    let g := 2*(k:Int)*(d-b)
    equations k t mask (sideH k (d-b) s) (g*a) (g*b)
      (rightH k t i₀ (d-b) s (g*a)) (topH k (d-b) (g*b)) := by
  have h := f.2.2
  have u : rightH k t i₀ (d-b) s (2*k*(d-b)*a)=2*k*(d-b)*c := by
    unfold rightH;grind
  have w : topH k (d-b) (2*k*(d-b)*b)=2*k*(d-b)*d := by unfold topH;grind
  dsimp only
  rw [u,w]
  exact amplify e _

theorem unscaleRow {w : Candidate} (p : g≠0)
    (e : matchesRow w k t mask (g*s) (g*a) (g*b) (g*c) (g*d)) :
    matchesRow w k t mask s a b c d := by
  obtain ⟨h,l,m,u,v,o,r⟩ := e
  refine ⟨h,l,m,?_,?_,?_,?_⟩ <;> apply Int.eq_of_mul_eq_mul_left p <;> grind

/-- The remaining obligation is a search in the height ratio m/n and
two coordinates X,Y. The central weight i is one of the finite inputs. -/
def HeightComplete (k : Nat) :=
  ∀t z,(t,z)∈remaining k → ∀i,0<i → i<k → ∀m n X Y : Int,
    0<n → 0<m → m<2*n →
    equations k t z (sideH k m n) X Y (rightH k t i m n X) (topH k m Y) →
      ∃w∈candidates,matchesRow w k t z (sideH k m n) X Y
        (rightH k t i m n X) (topH k m Y)

theorem heightSuffices (r : HeightComplete k) : CompleteAt k := by
  intro t z j s a b c d p q u e
  obtain ⟨i,f⟩ := centralFee e
  have k0 : 0<(k:Int) := by have := f.1;have := f.2.1;omega
  have h := substitute f e
  obtain ⟨w,l,o⟩ := r t z j i f.1 f.2.1 _ _ _ _ p q u h
  have eq := f.2.2
  have e1 : rightH k t i (d-b) s (2*k*(d-b)*a)=2*k*(d-b)*c := by
    unfold rightH;grind
  have e2 : topH k (d-b) (2*k*(d-b)*b)=2*k*(d-b)*d := by unfold topH;grind
  rw [sideH,e1,e2] at o
  have pos := Int.mul_pos (Int.mul_pos (by decide : (0:Int)<2) k0) q
  exact ⟨w,l,unscaleRow (by omega : 2*(k:Int)*(d-b)≠0) o⟩

theorem finalReduction (u : Narrow04.Index k) (g : Dissection s k ps) (h : HeightComplete k) :
    NoSmall (hex s) ps ∧
      ∃n,Weave.Count s ps n ∧ 0<n ∧ 1+5*n≤k ∧
        (k=10 → n=1 ∧ ∀v w,active (hex s) (cuts (hex s) ps) v →
          active (hex s) (cuts (hex s) ps) w → Weave.Walk s ps v w) ∧
        (k=11 ∨ k=13 → n≤2) ∧ (k=17 → n≤3) := result u g (heightSuffices h)
#print axioms substitute
#print axioms finalReduction

end Ring65
