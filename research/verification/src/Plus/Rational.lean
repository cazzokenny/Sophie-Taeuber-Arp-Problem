import Plus.Four
import Plus.Peeling
/-! Exact denominator clearing for finite rational constructions. -/
open Poly
namespace Peel
def eventually (P : Int → Prop) := ∃ d : Int, 0<d ∧ ∀ k : Int, 0<k → P (d*k)

theorem eventually.both {P Q} (p : eventually P) (q : eventually Q) :
    eventually (fun d => P d ∧ Q d) := by
  obtain ⟨a,A,u⟩ := p
  obtain ⟨b,B,v⟩ := q
  refine ⟨a*b,Int.mul_pos A B,fun k h => ⟨?_,?_⟩⟩
  · rw [Int.mul_assoc];exact u _ (Int.mul_pos B h)
  · rw [Int.mul_comm a b, Int.mul_assoc];exact v _ (Int.mul_pos A h)
theorem eventually.imp {P Q} (p : eventually P) (h : ∀ d, 0<d → P d → Q d) :
    eventually Q := by
  obtain ⟨a,A,u⟩ := p
  exact ⟨a,A,fun k v => h _ (Int.mul_pos A v) (u k v)⟩
theorem eventually.some {P} (p : eventually P) : ∃ d : Int, 0<d ∧ P d := by
  obtain ⟨a,A,u⟩ := p
  exact ⟨a,A,by simpa using u 1 (by decide)⟩

def sc (d : Int) (x : Rat) (a : Int) := (a:Rat)=x*d

theorem clearRat (x : Rat) : eventually (fun d => ∃ a : Int, sc d x a) := by
  have h := x.num_divInt_den
  rw [Rat.divInt_eq_div] at h
  have p := x.den_pos
  have v : x*(x.den:Rat)=x.num := by
    rw [Rat.intCast_natCast] at h
    have e := congrArg (fun v => v*(x.den:Rat)) h
    dsimp only at e
    rw [Rat.div_mul_cancel (by have := Rat.natCast_pos.mpr p;grind)] at e
    exact e.symm
  refine ⟨x.den,by omega,?_⟩
  intro k hk
  refine ⟨x.num*k,?_⟩
  unfold sc;rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_natCast,←Rat.mul_assoc,v]

theorem castPos {d : Int} (h : 0<d) : (0:Rat)<d := by
  simpa using Rat.intCast_lt_intCast.mpr h
theorem sc.lt {d x y a b} (hx : sc d x a) (hy : sc d y b) (hd : 0<d) (h : x<y) : a<b := by
  apply Rat.intCast_lt_intCast.mp
  rw [hx,hy]
  exact Rat.mul_lt_mul_of_pos_right h (castPos hd)
theorem sc.nonneg {d x a} (hx : sc d x a) (hd : 0<d) (h : 0≤x) : 0≤a := by
  have e : sc d 0 0 := by unfold sc;grind
  apply Rat.intCast_le_intCast.mp
  rw [e,hx]
  exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (castPos hd))
theorem sc.pos {d x a} (hx : sc d x a) (hd : 0<d) (h : 0<x) : 0<a :=
  sc.lt (by unfold sc;grind : sc d 0 0) hx hd h
theorem sc.sub {d x y a b} (hx : sc d x a) (hy : sc d y b) : sc d (x-y) (a-b) := by
  unfold sc at *;rw [Rat.intCast_sub,hx,hy];grind
theorem sc.add {d x y a b} (hx : sc d x a) (hy : sc d y b) : sc d (x+y) (a+b) := by
  unfold sc at *;rw [Rat.intCast_add,hx,hy];grind
theorem sc.val {d x a} (hx : sc d x a) (hd : 0<d) : (a:Rat)/d=x := by
  rw [hx,Rat.mul_div_cancel (by have := castPos hd;grind)]
theorem one (d : Int) : sc d 1 d := by unfold sc;grind
theorem zero (d : Int) : sc d 0 0 := by unfold sc;grind

abbrev Key := Rat × Rat × Rat
def shape (x y c : Rat) : Key := (c,x+y,min x y)
def strip (x : Rat) := shape x (1/x) 0
theorem shape_eq {x y c u v d} (e : shape x y c = shape u v d) :
    c=d ∧ (x=u ∧ y=v ∨ x=v ∧ y=u) := by
  simp only [shape,Prod.mk.injEq] at e
  grind
def hi (p : Box) := max (X p) (max (Y p) (Z p))
def lo (p : Box) := min (X p) (min (Y p) (Z p))
def dim (p : Box) := X p+Y p+Z p
def key (d : Int) (p : Box) : Key :=
  (((dim p-2*hi p:Int):Rat)/d,((dim p-hi p:Int):Rat)/d,((lo p:Int):Rat)/d)

theorem conKey {p q} (h : Cong p q) (d : Int) : key d p=key d q := by
  have a := perm3 h.perm
  have k : dim p=dim q ∧ hi p=hi q ∧ lo p=lo q := by
    unfold dim hi lo;rcases a with v|v|v|v|v|v <;> omega
  unfold key;rw [k.1,k.2.1,k.2.2]

def tile (w h c : Int) : Box := ⟨0,w,0,h,0,w+h-c⟩
theorem keyTile {d x y c a b t} (hd : 0<d) (hx : sc d x a) (hy : sc d y b) (hc : sc d c t)
    (u : t<a) (v : t<b) : key d (tile a b t)=shape x y c := by
  have q : hi (tile a b t) = a+b-t := by unfold hi X Y Z tile;simp;omega
  have r : lo (tile a b t) = min a b := by unfold lo X Y Z tile;simp;omega
  have z : dim (tile a b t) = a+b+(a+b-t) := by simp [dim,X,Y,Z,tile]
  unfold key shape
  rw [q,r,z,show a+b+(a+b-t)-2*(a+b-t) = t by omega,
    show a+b+(a+b-t)-(a+b-t)=a+b by omega,hc.val hd,(hx.add hy).val hd]
  have f : sc d (min x y) (min a b) := by
    by_cases e : x<y
    · have w := hx.lt hy hd e
      rw [show min x y=x by grind,show min a b=a by omega];exact hx
    by_cases g : y<x
    · have w := hy.lt hx hd g
      rw [show min x y=y by grind,show min a b=b by omega];exact hy
    have hh : x=y := by grind
    subst y
    have ab := Rat.intCast_inj.mp (hx.trans hy.symm)
    subst b; rw [show min x x=x by grind,show min a a=a by omega];exact hx
  rw [f.val hd]

def Layout (d : Int) (p : Box) (ts : List Key) :=
  ∃ ps, Covers p ps ∧ (∀ a ∈ ps, a.ok ∧ a.area=2*d^2) ∧ ps.map (key d)=ts

theorem single {d x y c a b t} (hd : 0<d) (hx : sc d x a) (hy : sc d y b) (hc : sc d c t)
    (u : c<x) (v : c<y) (e : 0≤c) (ar : 2*x*y=2+c^2) :
    Layout d (tile a b t) [shape x y c] := by
  have m := hc.lt hx hd u
  have n := hc.lt hy hd v
  have o := hc.nonneg hd e
  refine ⟨[tile a b t],?_,?_,by simp [keyTile hd hx hy hc m n]⟩
  · intro q;simp [mass]
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    constructor
    · simp [Box.ok,tile];omega
    · have eq : 2*a*b-t^2=2*d^2 := by
        apply Rat.intCast_inj.mp
        unfold sc at hx hy hc
        simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_pow,hx,hy,hc]
        have g := congrArg (fun v => v*(d:Rat)^2) ar
        dsimp only at g;grind
      simp only [tile,Box.area];grind
#print axioms keyTile
#print axioms single
end Peel
