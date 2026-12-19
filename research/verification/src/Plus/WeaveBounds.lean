import Plus.WeaveCount
import Plus.NetLimits
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Weave
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}

variable {n : Nat}
open Narrow04
theorem componentCount (u : Index k) (g : Dissection s k ps) :
    ∃n, Count s ps n ∧ 0<n ∧ 1+4*n≤k ∧ ∀m,Count s ps m → m=n := by
  obtain ⟨cs,a⟩ := perfect u g
  have h := components u g (.inr a)
  exact ⟨_,countOfAtlas a,h.2,h.1,fun _ j => j.unique (countOfAtlas a)⟩

theorem budget (u : Index k) (g : Dissection s k ps) (h : Count s ps n) :
    0<n ∧ 1+4*n≤k := by
  obtain ⟨m,l,t,b,_⟩ := componentCount u g
  rw [h.unique l]; exact ⟨t,b⟩

theorem eleven (g : Dissection s 11 ps) (h : Count s ps n) : n=1 ∨ n=2 := by
  have := budget (.inr (.inl rfl)) g h;omega

theorem singletonAtlas (a : Atlas (hex s) ps cs) (m : c∈cs)
    (b : Division (hex s) qs) (t : cuts (hex s) qs=c.wall) :
    Atlas (hex s) qs [c] := by
  refine ⟨b,by simp,?_,?_,?_,?_⟩
  · simpa using a.placed _ m
  · rw [t];simp
  · simp
  · simp

theorem excess (u : Index k) (g : Dissection s k ps) (h : Count s ps n)
    (w : k<1+5*n) :
    ∃qs,Division (hex s) qs ∧ Joins ps qs ∧ qs.length=5 ∧
      ∃c,Atlas (hex s) qs [c] ∧ Cycle4 c := by
  obtain ⟨cs,a⟩ := perfect u g
  rw [h.unique (countOfAtlas a)] at w
  obtain ⟨c,m,t,qs,b,j,l,r⟩ := Path04.excess u g (.inr a) w
  exact ⟨qs,b,j,r,c,singletonAtlas a m b l,t⟩

theorem singleWalk (a : Atlas (hex s) ps cs) (r : cs.length=1)
    (h : active (hex s) (cuts (hex s) ps) v)
    (l : active (hex s) (cuts (hex s) ps) w) : Walk s ps v w := by
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp r
  have each {x : V} (t : active (hex s) (cuts (hex s) ps) x) : piece s c x := by
    obtain ⟨b,i,k⟩ := t
    obtain ⟨y,m,f⟩ := (a.trace _ _).mp k
    have := List.mem_singleton.mp m
    exact ⟨b,i,this ▸ f⟩
  rw [← identifies a List.mem_cons_self (each h)]
  exact each l

theorem ifNoSmall (b : Division (hex s) ps) (h : NoSmall (hex s) ps) :
    ∃n,Count s ps n ∧ 1+5*n≤ps.length ∧ (1<ps.length → 0<n) ∧
    (ps.length=10 → n=1 ∧ ∀v w,active (hex s) (cuts (hex s) ps) v →
      active (hex s) (cuts (hex s) ps) w → Walk s ps v w) ∧
    (ps.length=11 ∨ ps.length=13 → n≤2) ∧ (ps.length=17 → n≤3) := by
  obtain ⟨cs,a⟩ := drawing b
  have t := limitFive b a h
  have e := tenToThirteen b a h
  have r := seventeen b a h
  rcases a with ⟨_,v,_,l,f⟩|a
  · exact (noSmallChord b h v l f).elim
  exact ⟨_,countOfAtlas a,t.1,t.2,fun j => ⟨e.1 j,fun _ _ => singleWalk a (e.1 j)⟩,e.2,r⟩
#print axioms componentCount
#print axioms excess
#print axioms ifNoSmall

end Weave
