import Plus.RayPass
open Poly
namespace HalfNet
open D
set_option maxHeartbeats 2000000
variable {ps : List Box} {v w : V} {s : Int} {wide : Bool} {p q : Box} {d : D}
def start (s : Int) (wide : Bool) (v : V) (d : D) := inWin s wide (A v d) ∧ inWin s wide (B v d)
theorem advance (a : start s wide v d) (g : withinWin s wide p) {i : Int} (l : 0<i)
    (h : both p (travel v d i) d) : deep s wide (travel v d i) ∧ toward v d (travel v d i) := by
  cases wide <;> cases d <;> simp only [deep,withinWin,inWin,hex,interior,start,domain,bounds,toward,both,A,B,nxt,rev,Box.has,travel,V.z] at * <;> (try simp) <;> omega

theorem carry (b : Mesh s wide ps) (a : start s wide v d) (r : ray ps v d)
    {i : Nat} (hp : p∈ps) (e : both p (travel v d i) d) :
    ∃ w, toward v d w ∧ junction s wide ps w := by
  induction i generalizing p with
  | zero =>
    have u : travel v d (0:Nat) = v := by cases d <;> simp [travel]
    rw [u] at e
    exact False.elim (r _ hp e)
  | succ i ih =>
    let w := travel v d (i+1:Nat)
    obtain ⟨l,f⟩ := advance a (b.inside _ hp) (by omega) e
    by_cases g : ray ps w (rev d)
    · exact ⟨w,f,l,entry b l hp e g⟩
    obtain ⟨q,y,z⟩ := notRay g
    apply ih y
    unfold w at z
    have := along.mp z
    rwa [show ((i+1:Nat):Int)-1=i by omega] at this

theorem launch (b : Mesh s wide ps) (a : start s wide v d) (r : ray ps v d) :
    runs ps v d ∨ ∃ w, toward v d w ∧ junction s wide ps w := by
  by_cases h : ∃ w, toward v d w ∧ junction s wide ps w
  · exact .inr h
  left;intro p y
  by_cases k : stopAt v d p
  · exact k
  obtain ⟨u,e⟩ := witness (b.ok _ y) k
  have g := carry (i:=(delay p v d).toNat) b a r y
  rw [Int.toNat_of_nonneg u] at g
  exact False.elim (h (g e))


def cutX (ps : List Box) (x : Int) := ∀ p∈ps, p.b≤x ∨ x≤p.a
def cutY (ps : List Box) (y : Int) := ∀ p∈ps, p.d≤y ∨ y≤p.c
def cutZ (ps : List Box) (z : Int) := ∀ p∈ps, p.f≤z ∨ z≤p.e
def chord (s : Int) (ps : List Box) :=
  (∃ x, 0<x ∧ x<2*s ∧ cutX ps x) ∨ (∃ y, 0<y ∧ y<s ∧ cutY ps y) ∨
  (∃ z, 0<z ∧ z<2*s ∧ cutZ ps z)

theorem seam (b : Mesh s wide ps) (m : p∈ps)
    (h : p.has (A v d) ∧ ¬ p.has (B v d) ∨ p.has (B v d) ∧ ¬ p.has (A v d)) :
    ray ps v d := by
  intro q g e
  rcases h with h|h
  · have := unique b m g h.1 e.1
    subst q;exact h.2 e.2
  have := unique b m g h.1 e.2
  subst q;exact h.2 e.1

theorem any (b : Board s ps) (nt : ∀ p∈ps,p.area≠3*s^2) :
    chord s ps ∨ ∃ v, junction s false ps v := by
  have sp := b.pos
  obtain ⟨p,m,h⟩ := b.cover ⟨0,0,0,by decide,by decide⟩ (by simp only [inWin,domain];omega)
  have g := b.ok _ m
  have w : bounds s p := b.inside _ m
  simp only [Box.has,Box.ok,bounds] at h g w
  by_cases u : p.b<p.f
  · have a : start s false ⟨p.b,0⟩ N := by simp only [start,inWin,A,B,rev,nxt,domain];omega
    have r : ray ps ⟨p.b,0⟩ N := seam b m (by left;simp only [A,B,rev,nxt,Box.has];omega)
    rcases launch b a r with f|⟨v,_,k⟩
    · left;left;refine ⟨p.b,by omega,by omega,?_⟩
      intro q l
      have e := f _ l;have t : bounds s q := b.inside _ l;have i := b.ok _ l
      simp only [stopAt,V.z,bounds,Box.ok] at e t i;omega
    exact .inr ⟨v,k⟩
  by_cases t : p.d<p.f ∧ p.d<s
  · have a : start s false ⟨0,p.d⟩ E := by simp only [start,inWin,A,B,rev,nxt,domain];omega
    have r : ray ps ⟨0,p.d⟩ E := seam b m (by right;simp only [A,B,rev,nxt,Box.has];omega)
    rcases launch b a r with f|⟨v,_,k⟩
    · left;right;left;refine ⟨p.d,by omega,by omega,?_⟩
      intro q l
      have e := f _ l;have x : bounds s q := b.inside _ l;have i := b.ok _ l
      simp only [stopAt,V.z,bounds,Box.ok] at e x i;omega
    exact .inr ⟨v,k⟩
  by_cases z : p.f<2*s
  ·
    have a : start s false ⟨p.f,0⟩ L := by simp only [start,inWin,A,B,rev,nxt,domain];omega
    have r : ray ps ⟨p.f,0⟩ L := seam b m (by left;simp only [A,B,rev,nxt,Box.has];omega)
    rcases launch b a r with f|⟨v,_,k⟩
    · left;right;right;refine ⟨p.f,by omega,by omega,?_⟩
      intro q l
      have e := f _ l;have x : bounds s q := b.inside _ l;have i := b.ok _ l
      simp only [stopAt,V.z,bounds,Box.ok] at e x i;omega
    exact .inr ⟨v,k⟩
  apply False.elim;apply nt p m;unfold Box.area
  rw [show p.a=0 by omega,show p.c=0 by omega,show p.e=0 by omega,show p.b=2*s by omega,show p.d=s by omega,show p.f=2*s by omega];grind
end HalfNet
