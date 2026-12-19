import Plus.NetWeight
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {s a b e f : Int} {k : Nat} {ps : List Box} {F : Gates} {x y z : V} {i j : D}

def ahead (v : V) (d : D) (w : V) := v=w ∨ toward v d w
def Wall (F : Gates) (v : V) (d : D) (w : V) :=
  toward v d w ∧ ∀x,ahead v d x → toward x d w → ¬F x d
def Beam (F : Gates) (v : V) (d : D) := ∀x,ahead v d x → ¬F x d

theorem parts (h : toward v d w) (l : ahead v d x) : toward x d w ∨ ahead w d x := by
  rcases l with rfl|l
  · exact .inl h
  cases w;cases x;cases d <;> simp only [ahead,V.mk.injEq,toward,V.z] at * <;> omega
theorem Wall.glue (u : Wall F v d w) (l : Wall F w d x) : Wall F v d x := by
  have f := u.1;have t := l.1
  refine ⟨by cases d <;> simp only [toward] at f t ⊢ <;> omega,?_⟩
  intro y m n
  rcases parts u.1 m with b|b
  · exact u.2 _ m b
  exact l.2 _ b n
theorem Wall.far (u : Wall F v d w) (r : Beam F w d) : Beam F v d := by
  intro y m
  rcases parts u.1 m with b|b
  · exact u.2 _ m b
  exact r _ b

theorem Wall.back (o : Local F) (u : Wall F v d w) : Wall F w (rev d) v := by
  refine ⟨backward u.1,?_⟩
  intro y m n k
  have t := o.back _ _ k;rw [flipDir] at t
  apply u.2 (step y (rev d)) _ _ t
  · cases y;cases v;cases d <;> simp only [toward,ahead,step,V.mk.injEq,rev,V.z] at n ⊢ <;> omega
  rcases m with rfl|m <;> cases d <;> simp only [toward,step,V.z,rev,true_and] at * <;> omega

variable {c : Graph} {cs : List Graph}
theorem linkWall (a : Atlas p ps cs) (m : c∈cs) (t : c.link v d w) : Wall (gate ps) v d w := by
  have g := a.placed _ m
  refine ⟨g.points t,?_⟩
  rintro y (rfl|u) n
  · exact (a.part m (Graph.hereLink t)).2
  obtain ⟨s,o,l⟩ := t
  apply (a.part m (v:=y) (d:=d) ⟨s,o,.inr ?_⟩).2
  rcases l with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨⟨u,n⟩,.inl rfl⟩
  have j := backward u;have k := backward n;rw [flipDir] at j k
  exact ⟨⟨k,j⟩,.inr rfl⟩

theorem sideWall (a : Atlas p ps cs) (m : c∈cs) (l : Side c d v w) : Wall (gate ps) v d w := by
  induction l with
  | single t => exact linkWall a m t
  | join t _ ih => exact (linkWall a m t).glue ih

theorem farEnd (g : Placed p c) (l : c.link v d w) (n : w∉c.nodes) (b : ahead w d x)
    (u : both p x d) : False := by
  obtain ⟨s,m,f⟩ := l;have i := g.ends _ m;have j := g.anchor _ m
  have r : v∈c.nodes ∧ ¬Deep p w := by grind
  have a := g.core _ r.1;have k := g.points (show c.link v d w from ⟨s,m,f⟩)
  have h := r.2
  rcases b with rfl|b <;> cases d <;>
    simp only [both,Deep,Box.has,toward,V.z,A,B,rev,nxt] at * <;> omega

theorem beamOf (a : Atlas p ps cs) (m : c∈cs) (l : Full c d v) : Beam (gate ps) v d := by
  induction l with
  | finish t n =>
    apply (linkWall a m t).far
    intro x b h;exact farEnd (a.placed _ m) t n b (a.toDivision.cap h)
  | more t _ ih => exact (linkWall a m t).far ih

end Net45
