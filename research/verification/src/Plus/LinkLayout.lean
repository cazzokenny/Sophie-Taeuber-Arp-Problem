import Plus.LinkVertical
import Plus.LinkHorizontal
open Poly Peel
namespace Link
set_option maxHeartbeats 2100000
variable {p m a b c e : Nat} {s r w h t : Rat}

/-- Twice the area in a d by y rectangle on the side below the line
of slope -1 through (d,0). This includes a ray that hits a corner. -/
def cap (d y : Rat) := if d≤y then d^2 else 2*d*y-y^2
theorem capL (g : s≤t) : cap s t=s^2 := by simp [cap,g]
theorem capR (g : t≤s) : cap s t=2*s*t-t^2 := by unfold cap;split <;> grind

/-- Either ordering of the side lengths. Each area equation uses twice the
determinant area. c,e are the lower and upper regions. -/
structure Layout (p m : Nat) (w h s r t : Rat) (a b c e : Nat) : Prop where
  dim : (w=1 ∧ p*h=3*(m:Rat)) ∨ (h=1 ∧ p*w=3*(m:Rat))
  box : 0<s ∧ 0<r ∧ s+r<w ∧ 0<t ∧ t<h
  left : p*(2*s*t+cap s (h-t))=6*(a:Rat)
  right : p*(2*r*(h-t)+cap r t)=6*(b:Rat)
  bottom : p*(2*(w-s)*t-cap r t)=6*(c:Rat)
  top : p*(2*(w-r)*(h-t)-cap s (h-t))=6*(e:Rat)

theorem Layout.flip (g : Layout p m w h s r t a b c e) :
    Layout p m w h r s (h-t) b a e c := by
  have l := g.box
  refine ⟨g.dim,by grind,?_,?_,?_,?_⟩
  all_goals try rw [show h-(h-t)=t by grind]
  exact g.right
  exact g.left
  exact g.top
  exact g.bottom

theorem Layout.dims (g : Layout p m w h s r t a b c e) (sm : 3*m<p) :
    (w=1 ∧ h<1) ∨ (h=1 ∧ w<1) := by
  have k := Rat.natCast_lt_natCast.mpr sm
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at k
  have P := Rat.natCast_pos.mpr (show 0<p by omega)
  rcases g.dim with ⟨i,j⟩|⟨i,j⟩
  · exact .inl ⟨i,small P (by grind)⟩
  exact .inr ⟨i,small P (by grind)⟩

theorem Layout.mixed (g : Layout p m w h s r t a b c e)
    (hp : IsPrime p) (lp : 11≤p) (sm : 3*m<p)
    (x : s≤h-t) (y : t≤r) : False := by
  have P := Rat.natCast_pos.mpr (show 0<p by omega)
  obtain ⟨l,_,_,z,_⟩ := g.box
  have A := g.left;have B := g.right;have C := g.bottom
  rw [capL x] at A;rw [capR y] at B C
  have i := congrArg (fun u : Rat => p*u) A
  have j := congrArg (fun u : Rat => p*u) B
  have k := congrArg (fun u : Rat => p*u) C
  dsimp only at i j k
  apply mixedEnds (w:=p*w) (h:=p*h) (r:=p*r) (a:=a) (b:=b) (c:=c)
    hp lp sm _ (Rat.mul_pos P z) (Rat.mul_pos P l)
  · have := Rat.mul_le_mul_of_nonneg_left x (Rat.le_of_lt P);grind
  · grind
  · grind
  · grind
  · rcases g.dim with d|d <;> grind

theorem Layout.center (g : Layout p m w h s r t a b c e)
    (hp : IsPrime p) (lp : 11≤p) (sm : 3*m<p)
    (x : h-t≤s) (y : t≤r) : w=1 ∧ p*h=3*(m:Rat) ∧ 2*t=h := by
  have P := Rat.natCast_pos.mpr (show 0<p by omega)
  have d := g.box;have k0 := g.dims sm
  have W : w=1 := by grind
  have G := g.dim
  have H : p*h=3*(m:Rat) := by grind
  have A := g.left;have B := g.right;have C := g.bottom
  rw [capR x] at A;rw [capR y] at B C
  have i := congrArg (fun u : Rat => p*u) A
  have j := congrArg (fun u : Rat => p*u) B
  have k := congrArg (fun u : Rat => p*u) C
  dsimp only at i j k
  have z := horizontal (a:=a) (b:=b) (c:=c) (w:=p*w) (u:=p*s) (r:=p*r)
    hp lp sm (by grind) H (Rat.mul_pos P d.2.2.2.1)
    (Rat.mul_lt_mul_of_pos_left d.2.2.2.2 P) (by grind) (by grind) (by grind)
  exact ⟨W,H,canc P (by grind)⟩

theorem Layout.classify (g : Layout p m w h s r t a b c e)
    (hp : IsPrime p) (lp : 11≤p) (sm : 3*m<p) :
    w=1 ∧ p*h=3*(m:Rat) ∧ 2*t=h ∧ h-t<s ∧ t<r := by
  have l := g.box
  by_cases x : s≤h-t
  · by_cases y : r≤t
    · exfalso
      have A := g.left;have B := g.right;have C := g.bottom;have D := g.top
      rw [capL x] at A D;rw [capL y] at B C
      have K := g.dims sm
      apply vertical (w:=w) (h:=h) (u:=s) (r:=r) (t:=2*t) (m:=m) hp lp
      refine ⟨g.dim,by grind,by grind,by grind,⟨a,by grind⟩,⟨b,by grind⟩,
        ⟨a+c,?_⟩,⟨b+e,?_⟩⟩
      all_goals rw [Rat.natCast_add];grind
    exact False.elim (g.mixed hp lp sm x (by grind))
  by_cases y : r≤t
  · exact False.elim (g.flip.mixed hp lp sm (by grind) (by grind))
  obtain ⟨i,j,k⟩ := g.center hp lp sm (by grind) (by grind)
  exact ⟨i,j,k,by grind,by grind⟩
#print axioms Layout.classify
end Link
