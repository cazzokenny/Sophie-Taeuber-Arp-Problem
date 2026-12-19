import Plus.RayRegion
open Poly Junction Peel Few
namespace HalfNet
set_option maxHeartbeats 2100000
def U (s : Int) : Box := ⟨0,2*s,0,s,0,2*s⟩
structure Half (s : Int) (m : Nat) (ps : List Box) : Prop where
  pos : 0<s
  lo : 2≤m
  hi : m≤4
  part : Part s (2*m) (U s) ps
variable {s : Int} {m : Nat} {ps qs : List Box} {p r : Box}

def measure (s : Int) (m i : Nat) (a : Int) := (m:Int)*a=3*i*s^2
theorem measureOf {i : Nat} (h : weight s (2*m) i r) : measure s m i r.area := by
  unfold weight at h;rw [Int.natCast_mul,show ((2:Nat):Int)=2 by rfl] at h
  unfold measure;grind
theorem Half.area (g : Half s m ps) (x : p∈ps) : (m:Int)*p.area=3*s^2 := by
  have a := measureOf (g.part.areas p x);simpa [measure] using a

theorem Half.len (g : Half s m ps) : ps.length=m := by
  have a := measureOf g.part.weightOf
  simp only [measure,U,Box.area] at a
  have t := Int.mul_pos g.pos g.pos
  have : (ps.length:Int)=m := Int.eq_of_mul_eq_mul_left (show 3*s^2≠0 by grind) (by grind)
  omega
theorem Half.nontrivial (g : Half s m ps) (p : Box) (x : p∈ps) : p.area≠3*s^2 := by
  intro h
  have e := g.area x
  have u := Int.mul_pos g.pos g.pos
  have w : (m:Int)=1 := Int.eq_of_mul_eq_mul_right (show 3*s^2≠0 by grind) (by grind)
  have := g.lo;omega
theorem Half.board (g : Half s m ps) : Board s ps := by
  refine ⟨g.len.symm ▸ g.hi,g.pos,g.part.ok,?_,?_,?_,?_⟩
  · intro p x
    have h := coordinates (g.part.ok p x) (subset g.part x)
    simp only [U,withinWin,bounds] at h ⊢;omega
  · intro p x q y n
    have a : ∀ t,p.has t → ¬q.has t := by
      intro t l u
      have := either x y n l u;rw [g.part.cover] at this;unfold Box.ind at this;grind
    have := Few.separate (g.part.ok _ x) (g.part.ok _ y) a
    unfold Few.Before at this;unfold split;omega
  · intro t h
    apply draw;rw [g.part.cover];unfold Box.ind
    have := t.low
    rw [if_pos (by simp only [inWin,domain,U,Box.has] at *;omega)];decide
  intro m4 p x u e
  have w := g.area x
  rw [show m=4 by have := g.len;omega,e] at w
  norm_cast at w
  have pp := Int.mul_pos g.pos g.pos
  have prime : IsPrime 3 := by constructor;decide;intro i l h;rw [show i=2 by omega];decide
  by_cases z : 0<u
  · exact Poly.Edge.noSquareGrid prime (2*u) s (by omega) (by norm_cast;grind)
  by_cases z' : u=0
  · rw [z'] at w;grind
  exact Poly.Edge.noSquareGrid prime (-2*u) s (by omega) (by norm_cast;grind)

theorem Half.reg (g : Half s m ps) (o : r.ok)
    (a : ∀ t, r.has t → domain s t) (c : closed ps r) :
    ∃ qs, qs.Sublist ps ∧ Part s (2*m) r qs := by
  apply subregion g.part o _ c
  intro t l
  have := a t l;have := t.low;have := t.high;simp only [Box.has,U,domain] at *;omega

theorem nonempty (g : Part s (2*m) r ps) : 0<ps.length := by
  cases ps with
  | cons => simp
  | nil =>
    have h := g.valid;unfold Box.ok at h
    obtain ⟨t,f⟩ := Few.cell (a:=r.a) (b:=r.b) (c:=r.c) (d:=r.d) (e:=r.e) (f:=r.f)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have y := g.cover t
    simp only [mass,Box.ind,if_pos (show r.has t from f)] at y;omega

theorem Half.weight (g : Half s m ps) (o : r.ok)
    (a : ∀ t, r.has t → domain s t) (c : closed ps r) :
    ∃ i,0<i ∧ measure s m i r.area := by
  obtain ⟨l,_,h⟩ := g.reg o a c
  exact ⟨l.length,nonempty h,measureOf h.weightOf⟩
#print axioms Half.board
end HalfNet
