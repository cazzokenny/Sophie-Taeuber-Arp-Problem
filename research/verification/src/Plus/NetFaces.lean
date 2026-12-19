import Plus.NetGrow
import Plus.Sectors
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}
variable {F : Gates}
def atom (t : Cell) : Box := ⟨t.x,t.x+1,t.y,t.y+1,t.z,t.z+1⟩
def Face (F : Gates) (p q : Box) := Window F p q ∧ Shut F q

theorem single (t : Cell) : (atom t).ok ∧ (atom t).has t ∧ Clear F (atom t) := by
  have := t.low;have := t.high
  refine ⟨by simp [atom,Box.ok];omega,by simp [atom,Box.has];omega,?_⟩
  intro v d h
  cases d <;> simp only [both,atom,A,B,nxt,rev,Box.has] at h <;> omega

theorem enclosing (g : Local F) (cap : ∀ v d,F v d → both p v d) (k : p.has t) :
    ∃ q, Face F p q ∧ q.has t := by
  let small : Nat → Prop := fun i => ∃ q : Box, Window F p q ∧ q.has t ∧ (size p-size q).toNat=i
  obtain ⟨a,b,c⟩ := single (F:=F) t
  have sub : Under (atom t) p := by simp only [atom,Under,Box.has] at *;omega
  obtain ⟨n,⟨q,h,m,rfl⟩,j⟩ := Zig.minimum (P:=small) ⟨_,_,⟨g,cap,a,sub,c⟩,b,rfl⟩
  refine ⟨q,⟨h,?_⟩,m⟩
  intro v d f s
  by_cases u : q.has (B v d)
  · exact u
  obtain ⟨r,o,i,l,w,y⟩ := more h f s u
  have := less i
  exact False.elim (j (size p-size r).toNat (by omega) ⟨r,⟨g,cap,o,i,y⟩,below l m,rfl⟩)

def origin (p : Box) : V := ⟨p.a,p.e-p.a⟩
def pin (p : Box) := if p.e-p.a<p.d then A (origin p) E else A (origin p) R

theorem pinned (a : p.ok) : p.has (pin p) := by
  unfold pin;split <;> simp only [A,origin,Box.has,Box.ok] at * <;> omega

def Stable (q : Box) (P : Cell → Prop) :=
  ∀ v d,both q v d → (P (A v d) ↔ P (B v d))

theorem descends (a : q.ok) {P : Cell → Prop} (f : Stable q P)
    (h : q.has t) : P t ↔ P (pin q) := by
  have side (v : V) (s : q.has (A v E)) (r : q.has (A v R)) :
      P (A v E) ↔ P (A v R) := f v E ⟨s,r⟩
  suffices ∀ n : Nat, t.x+t.z≤q.a+q.e+n → (P t ↔ P (pin q)) by
    exact this (t.x+t.z-q.a-q.e).toNat (by omega)
  intro n
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    intro b
    let v : V := ⟨t.x,t.z-t.x⟩
    have l := t.low;have r := t.high
    have c : t=A v E ∨ t=A v R := by
      by_cases k : t.x+t.y=t.z
      · left;apply cellEq <;> simp [A,v] <;> omega
      right;apply cellEq <;> simp [A,v] <;> omega
    have lo : q.a≤t.x ∧ q.e≤t.z := by unfold Box.has at h;omega
    by_cases m : t.x=q.a ∧ t.z=q.e
    · have o : v=origin q := by simp [origin,v,m]
      rw [o] at c
      have k := pinned a
      unfold pin at k ⊢
      split at k <;> rename_i e
      · rw [if_pos e]
        rcases c with eq|eq
        · rw [eq]
        rw [eq] at h ⊢;exact (side _ k h).symm
      rw [if_neg e]
      rcases c with eq|eq
      · rw [eq] at h ⊢;exact side _ h k
      rw [eq]
    have dn : 0<n := by omega
    have east (s : q.has (A v E)) (u : q.a<t.x) : P (A v E) ↔ P (pin q) := by
      have g : q.has (A v N) := by simp only [A,Box.has,v] at s ⊢;omega
      exact (f v N ⟨g,s⟩).symm.trans (ih (n-1) (by omega) g (by simp only [A,v];omega))
    have south (s : q.has (A v R)) (u : q.e<t.z) : P (A v R) ↔ P (pin q) := by
      have g : q.has (A v S) := by simp only [A,Box.has,v] at s ⊢;omega
      exact (f v R ⟨s,g⟩).trans (ih (n-1) (by omega) g (by simp only [A,B,nxt,rev,v];omega))
    rcases c with e|e
    · have s : q.has (A v E) := e ▸ h
      rw [e]
      by_cases y : q.a<t.x
      · exact east s y
      have u : q.has (A v R) := by simp only [A,v,Box.has,Box.ok] at s a ⊢;omega
      exact (side v s u).trans (south u (by omega))
    have s : q.has (A v R) := e ▸ h
    rw [e]
    by_cases y : q.e<t.z
    · exact south s y
    have u : q.has (A v E) := by simp only [A,v,Box.has,Box.ok] at s a ⊢;omega
    exact (side v u s).symm.trans (east u (by omega))

theorem contain (l : Local F) (a : q.ok) (f : Clear F q) (g : Shut F p)
    (s : q.has t) (r : p.has t) : Under q p := by
  have k : Stable q p.has := by
    intro v d u
    have m := f _ _ u
    refine ⟨g _ _ m,?_⟩
    have w := g _ _ (l.back v d m)
    rwa [(atOther v d).1,(atOther v d).2] at w
  exact Junction.coordinates a (fun _ i => (descends a k i).mpr ((descends a k s).mp r))

theorem disjoint (a : Face F h p) (b : Face F h q) (s : q.has t) (r : p.has t) : p=q := by
  have x := contain a.1.loc b.1.ok b.1.pass a.2 s r
  have y := contain a.1.loc a.1.ok a.1.pass b.2 r s
  exact Junction.ext a.1.ok b.1.ok (fun _ => ⟨below y,below x⟩)
end Net45
