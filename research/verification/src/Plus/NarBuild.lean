import Plus.NarRepeat
open Poly
namespace Narrow
set_option maxHeartbeats 2100000
variable {p : Nat} {k R W L s : Int}

/-- A sufficient tree with just terminal pieces and equal strips.
    This has no constructor for any omitted subtree. -/
inductive Strips (A w : Int) : Int → Int → List Cell → Prop where
  | leaf {r} (y : 0<w) (t : w<r) (a : w*(2*r-w)=2*A) :
      Strips A w r 1 [.trap w r]
  | leg {d r m ts} (u : 0<m) (y : 0<w) (t : 0<d) (e : w*d=A)
      (f : w*(2*r-w)=2*m*A) (g : Strips A w r m ts) :
      Strips A w (r+d) (1+m) (.box w d::ts)

theorem Strips.tree {A w r m : Int} {ts : List Cell} (z : Strips A w r m ts) :
    Tree A (.trap w r) m ts := by
  induction z with
  | leaf a b c => exact .leaf a b c
  | leg a b c e f _ ih =>
    exact Tree.leg (i:=1) (ts:=[_]) (by decide) a c (by rw [Int.one_mul];exact e)
      f (.rect b c e) ih

/-- Repeatedly cut a single parallel strip from the same leg. -/
theorem layer {A w b d : Int} (y : 0<w) (h : 0<d) (a : w*d=A)
    (g : w=2*b) (q : b<d) (n : Nat) :
    ∃ ts, Strips A w (b+((n:Int)+1)*d) (n+1) ts ∧ ts.length=n+1 := by
  induction n with
  | zero =>
    refine ⟨_,.leaf y (by grind) (by grind),rfl⟩
  | succ n ih =>
    obtain ⟨ts,u,v⟩ := ih
    have t : ((n+1:Nat):Int)=n+1 := by simp
    rw [t,show b+((n:Int)+1+1)*d=b+((n:Int)+1)*d+d by grind,show (n:Int)+1+1=1+(n+1) by omega]
    exact ⟨_,.leg (by omega) y h a (by grind) u,by simp [v]⟩

theorem Frame.construct (f : Frame p k R W L) (t : R=k*s) :
    ∃ ts, Strips (L*p) W ((p+24*k)*R) k ts ∧ (ts.length:Int)=k := by
  have g := f.light
  have y := f.rpos;have i := f.kpos
  have h : 0<s := Int.lt_of_mul_lt_mul_left (a:=k) (by grind) (by omega)
  have q := Int.mul_lt_mul_of_pos_right f.narrow h
  have d : W*(p*s)=L*p := by rw [f.width,f.area,t];grind
  have a : 24*k*R<p*s := by rw [t];grind
  obtain ⟨ts,b,l⟩ := layer (b:=24*k*R) g.2.1 (Int.mul_pos (show 0<(p:Int) by omega) h) d
    (by rw [f.width];grind) a (k-1).toNat
  rw [show (↑(k-1).toNat:Int)+1=k by omega,show 24*k*R+k*(p*s)=(p+24*k)*R by rw [t];grind] at b
  exact ⟨ts,b,by omega⟩

theorem lattice (f : Frame p k R W L) :
    (∃ ts, Tree (L*p) (.trap W ((p+24*k)*R)) k ts ∧ (ts.length:Int)=k) ↔ k∣R := by
  constructor
  · rintro ⟨_,z,_⟩;exact (frameBound f z).1
  rintro ⟨s,t⟩
  obtain ⟨ts,a,b⟩ := f.construct t
  exact ⟨ts,a.tree,b⟩
end Narrow
