import Plus.NetDouble
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {s a b e f : Int} {k : Nat} {ps : List Box} {F : Gates} {x y z : V} {i j : D}

theorem blockTrio (p : IsPrime k) (m : 11≤k) (d : D) :
    ∀{F : Gates} {x y z : V}, Meter s k F → Deep (hex s) x → Deep (hex s) y → Deep (hex s) z →
    Wall F x d y → Wall F y (nxt d) z → Arms F x d → Beam F y (prev d) →
    Arms F z (rev (nxt d)) → False := by
  induction d using fromEast with
  | h =>
    rintro F ⟨a,b⟩ ⟨e,f⟩ ⟨u,v⟩ g l r t i j x y z
    have p1 : b=f := i.1.1;have p2 : e=u := j.1.1;subst f;subst u
    exact tripleBlock g p m ⟨i,x.1,x.2,y⟩ j z.1 z.2 l r t
  | t d ih =>
    intro F x y z g u v w t j l f r
    apply ih g.rot (dspin u) (dspin v) (dspin w) t.rot j.rot l.rot
    · have b := f.rot;rw [np] at b;rw [pn];exact b
    rw [commute (nxt d)];exact (show Arms (rotate F) (spin z) (nxt (rev (nxt d))) from r.rot)

theorem noAxis (g : Meter s k F) (p : IsPrime k) (m : 11≤k)
    (u : Deep (hex s) x) (l : Beam F x N) (r : Beam F x S) (a : 0≤x.x) : False := by
  have t : x.x<s := u.2.1
  have price : Price s k (Junction.cap s (s-x.x)) := by
    apply byCuts g _ _ (fun q => x.x≤q.x)
    · intro q;have := q.low;have := q.high;simp only [Junction.cap,Box.has,hex];omega
    · intro v _;rfl
    · intro v h
      have e : v.x≠x.x := by
        intro f
        by_cases j : v.y<x.y
        · exact leftDown g.loc (a:=x.x) (b:=x.y) r h ⟨f,j⟩
        apply l _ _ h
        cases v;cases x;simp only [ahead,toward,V.mk.injEq] at *;omega
      simp only [A,B,nxt,rev];omega
    · intro v _;rfl
    · simp only [Junction.cap,Box.ok];omega
    intro f;have := congrArg Box.a f;simp only [Junction.cap,hex] at this;omega
  obtain ⟨j,_,_,w⟩ := price
  have eq := Junction.chord (Junction.primeFree p) (by omega) (by omega) w
  rw [eq] at w
  unfold Junction.weight at w
  have sz := g.pos
  have l : (k:Int)=2*j := by
    rw [show (Junction.cap s s).area=3*s^2 by simp only [Junction.cap,Box.area];grind] at w
    have r : ((k:Int)-2*j)*(s*s)=0 := by grind
    have := Int.mul_pos sz sz;rcases Int.mul_eq_zero.mp r with r|r <;> omega
  exact p.2 2 (by decide) (by omega) (by omega)

theorem noChord (p : IsPrime k) (m : 11≤k) (d : D) :
    ∀{F : Gates} {x : V},Meter s k F → Deep (hex s) x → Beam F x d → Beam F x (rev d) → False := by
  induction d using fromEast with
  | h =>
    intro F x g u l r
    by_cases a : 0≤(spin x).x
    · exact noAxis g.rot p m (dspin u) l.rot r.rot a
    exact noAxis g.rot.neg p m (dneg (dspin u)) r.rot.neg l.rot.neg (by simp only [negV];omega)
  | t d ih =>
    intro F x g u l r
    exact ih g.rot (dspin u) l.rot (by rw [commute];exact r.rot)

end Net45
