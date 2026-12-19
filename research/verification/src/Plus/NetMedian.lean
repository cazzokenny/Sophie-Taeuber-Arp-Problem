import Plus.NetTriangle
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

def Mid3 (p x y z : Int) :=
  ((x≤p ∧ y≤p) ∨ (y≤p ∧ z≤p) ∨ (z≤p ∧ x≤p)) ∧
  ((p≤x ∧ p≤y) ∨ (p≤y ∧ p≤z) ∨ (p≤z ∧ p≤x))
def Median (m x y z : V) := Mid3 m.x x.x y.x z.x ∧ Mid3 m.y x.y y.y z.y
variable {c : Graph} {x y z a b u r s : V}
theorem uniq3 {a b x y z : Int} (g : Mid3 a x y z) (h : Mid3 b x y z) : a=b := by unfold Mid3 at *;grind
theorem sameMedian (h : Median a x y z) (k : Median b x y z) : a=b := by
  have f := uniq3 h.1 k.1;have l := uniq3 h.2 k.2;cases a;cases b;simp only [V.mk.injEq];exact ⟨f,l⟩

theorem medianPerm (h : Median a u r s) (j : u≠r) (k : r≠s) (l : u≠s)
    (p : u=x ∨ u=y ∨ u=z) (q : r=x ∨ r=y ∨ r=z) (t : s=x ∨ s=y ∨ s=z) :
    Median a x y z := by
  rcases p with rfl|rfl|rfl <;> rcases q with rfl|rfl|rfl <;>
    rcases t with rfl|rfl|rfl <;> first | contradiction | (unfold Median Mid3 at *;grind)
theorem forkCenter (g : Placed p c) (m : a∈c.nodes) (f : Fork (c.wall a))
    (h : ∀u,c.adj a u → u=x ∨ u=y ∨ u=z) : Median a x y z := by
  have w {i j : D} {v w : V} (s : c.link a i v) (t : c.link a j w) (e : i≠j) : v≠w := by
    intro r;subst w;exact e (sameDir (g.points s) (g.points t))
  rcases f with ⟨d,e,k⟩|⟨d,e,k⟩ <;>
    obtain ⟨u,l⟩ := g.linkAt m d <;> obtain ⟨r,n⟩ := g.linkAt m e <;>
    obtain ⟨s,o⟩ := g.linkAt m k <;>
    refine medianPerm ?_ (w l n (by decide)) (w n o (by decide)) (w l o (by decide))
      (h u ⟨_,l⟩) (h r ⟨_,n⟩) (h s ⟨_,o⟩) <;>
    have i := g.points l <;> have j := g.points n <;> have t := g.points o <;>
    simp only [toward,V.z,Median,Mid3] at i j t ⊢ <;> grind

def Neighbors (c : Graph) (a x y z : V) := ∀u,c.adj a u ↔ (u=x ∨ u=y ∨ u=z)
theorem noBipartite (g : Placed p c) (t : NoTriangle c) (ang : ∀v∈c.nodes,star (c.wall v))
    (d : a≠b) (ma : a∈c.nodes) (mb : b∈c.nodes) (u : x∈c.nodes) (v : y∈c.nodes) (w : z∈c.nodes)
    (f : Neighbors c a x y z) (k : Neighbors c b x y z) : False := by
  have q : ∀j,j=x ∨ j=y ∨ j=z → j∈c.nodes := by grind
  have h := pairedFork g t d ma mb (ang _ ma)
    (fun j l => ⟨q _ ((f j).mp l),(k j).mpr ((f j).mp l)⟩)
  have r := pairedFork g t (Ne.symm d) mb ma (ang _ mb)
    (fun j l => ⟨q _ ((k j).mp l),(f j).mpr ((k j).mp l)⟩)
  exact d (sameMedian (forkCenter g ma h (fun j => (f j).mp)) (forkCenter g mb r (fun j => (k j).mp)))

end Net45
