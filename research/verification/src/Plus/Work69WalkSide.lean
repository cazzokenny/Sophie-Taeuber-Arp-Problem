import Plus.Work69Turn
import Plus.Work69Monotone
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Rim69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

variable {a b : Int}

/-- An actual interface at a lattice site, in some direction. -/
def hits (s : Int) (ps : List Box) (v : V) := ∃d,cuts (hex s) ps v d

/-- At a site with no interface, adjacent occupied angular
sectors belong to the same original tile. -/
theorem back (r : Division (hex s) ps) (m : p∈ps) (h : ¬hits s ps v) (d : D)
    (f : p.has (A v (nxt d))) (t : (hex s).has (A v d)) : p.has (A v d) := by
  have eq : B v (nxt d)=A v d := by cases d <;> rfl
  have ok : (hex s).has (A v (nxt d)) := below (r.sub m) f
  have u : gate ps v (nxt d) := by
    apply Classical.byContradiction
    exact fun n => h ⟨_,⟨ok,by rw [eq];exact t⟩,n⟩
  obtain ⟨q,n,l,k⟩ := u
  rw [eq] at k
  rwa [r.one m n f l]

theorem advance {P : Int → Prop} (u : a≤b) (f : P a)
    (next : ∀i,a<i → i≤b → P (i-1) → P i) : P b := by
  have h : ∀n : Nat, a+n≤b → P (a+n) := by
    intro n
    induction n with
    | zero => simpa using fun _ : a≤b => f
    | succ n ih =>
      intro h
      apply next _ (by omega) h
      rw [show a+(↑(n+1):Int)-1=a+n by omega]
      exact ih (by omega)
  have t := h (b-a).toNat (by omega)
  rwa [show a+(↑(b-a).toNat:Int)=b by omega] at t

def arc (s a : Int) (v : V) :=
  (v.y = -s ∧ a<v.x ∧ v.x<s) ∨
  (v.x = s ∧ -s≤v.y ∧ v.y<0) ∨
  (v.z = s ∧ 0≤v.y ∧ v.y<a)

theorem bottomEnd (r : Division (hex s) ps) (m : p∈ps)
    (l : 0≤a) (k : a<s) (f : p.has (A ⟨a,-s⟩ E))
    (h : ∀v,arc s a v → ¬hits s ps v) :
    p.has (A ⟨s,-s⟩ N) := by
  have b : p.has (A ⟨s-1,-s⟩ E) := by
    apply advance (P:=fun i => p.has (A ⟨i,-s⟩ E)) (by omega : a≤s-1) f
    intro i u w x
    have t := h ⟨i,-s⟩ (.inl ⟨rfl,u,by dsimp;omega⟩)
    have z : p.has (A ⟨i,-s⟩ L) := by simp only [Box.has,A] at x ⊢;omega
    apply back r m t E
    · apply back r m t N z;simp only [Box.has,A,hex];omega
    simp only [Box.has,A,hex];omega
  apply back r m (h ⟨s,-s⟩ (.inr (.inl (by dsimp;omega)))) N
  · simp only [Box.has,A,nxt] at b ⊢;omega
  simp only [Box.has,A,hex];omega

end Rim69
