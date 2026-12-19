import Plus.Work69WalkSide
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Rim69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

variable {a : Int}

theorem rightEnd (r : Division (hex s) ps) (m : p∈ps)
    (l : 0≤a) (k : a<s) (f : p.has (A ⟨s,-s⟩ N))
    (h : ∀v,arc s a v → ¬hits s ps v) :
    p.has (A ⟨s,0⟩ W) := by
  have b : p.has (A ⟨s,-1⟩ N) := by
    apply advance (P:=fun i => p.has (A ⟨s,i⟩ N)) (by omega : -s≤ -1) f
    intro i u w x
    have t := h ⟨s,i⟩ (.inr (.inl (by dsimp;omega)))
    have z : p.has (A ⟨s,i⟩ W) := by simp only [Box.has,A] at x ⊢;omega
    apply back r m t N
    · apply back r m t L z;simp only [Box.has,A,hex];omega
    simp only [Box.has,A,hex];omega
  simp only [Box.has,A] at b ⊢;omega

theorem upperEnd (r : Division (hex s) ps) (m : p∈ps)
    (l : 0≤a) (k : a<s) (f : p.has (A ⟨s,0⟩ W))
    (h : ∀v,arc s a v → ¬hits s ps v) : p.a≤s-a ∧ a≤p.d := by
  by_cases e : a=0
  · simp only [Box.has,A] at f;omega
  have start : p.has (A ⟨s-0,0⟩ L) := by
    rw [Int.sub_zero]
    apply back r m (h ⟨s,0⟩ (.inr (.inr (by simp only [V.z];omega)))) L f
    simp only [Box.has,A,hex];omega
  have b : p.has (A ⟨s-(a-1),a-1⟩ L) := by
    apply advance (P:=fun i => p.has (A ⟨s-i,i⟩ L)) (by omega : 0≤a-1) start
    intro i u w x
    have t := h ⟨s-i,i⟩ (.inr (.inr (by simp only [V.z];omega)))
    have z : p.has (A ⟨s-i,i⟩ S) := by simp only [Box.has,A] at x ⊢;omega
    apply back r m t L
    · apply back r m t W z;simp only [Box.has,A,hex];omega
    simp only [Box.has,A,hex];omega
  simp only [Box.has,A] at b;omega

/-- A silent two-side arc would force the same polygon to occupy
a region of area at least one sixth of the hexagon. -/
theorem tooWide (r : Division (hex s) ps) (l : 0≤a) (k : a<s)
    (h : ∀v,arc s a v → ¬hits s ps v) :
    ∃p∈ps,s*s≤p.area := by
  obtain ⟨p,m,f⟩ := r.get (t:=A ⟨a,-s⟩ E) (by simp only [Box.has,A,hex];omega)
  have b := bottomEnd r m l k f h
  have t := rightEnd r m l k b h
  have e := upperEnd r m l k t h
  have u := r.sub m
  simp only [A,Box.has,Under,hex] at f b t u
  let j := min a (s-a)
  let q : Box := ⟨j,s,-s,a,a-s,s⟩
  have x : q.ok := by simp only [q,j,Box.ok];omega
  have d : Under q p := by simp only [q,j,Under];omega
  refine ⟨_,m,Int.le_trans ?_ (Floor69.monoArea x (r.ok _ m) d)⟩
  have z : 0≤j := by unfold j;omega
  have y : 2*j≤s := by unfold j;omega
  have c := Int.mul_le_mul_of_nonneg_right y z
  have i := Int.mul_le_mul_of_nonneg_left y (by omega : 0≤s)
  have w := Int.mul_nonneg z z
  have w' : q.area=2*s*s-3*j*j := by
    simp only [q,Box.area]
    rcases (show j=a ∨ j=s-a by unfold j;omega) with f|f <;> rw [f] <;> grind
  grind

end Rim69
