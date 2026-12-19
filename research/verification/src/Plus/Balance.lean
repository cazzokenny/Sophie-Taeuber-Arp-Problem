import Plus.Dilate
/-! A boundary valuation derived from equality on unit cells, including
interior T-junctions. No adjacency or edge cancellation is assumed. -/
namespace Poly.Edge
def interval (a b x : Int) : Int := if a ≤ x ∧ x<b then 1 else 0
def sum (f : Int → Int) (x : Int) : Nat → Int
  | 0 => 0
  | n+1 => sum f x n + f (x+n)

theorem len (a b x : Int) (n : Nat) (ha : x≤a) (hb : a≤b) :
    sum (interval a b) x n = max 0 (min b (x+n)-a) := by
  induction n with
  | zero => simp only [sum,Int.natCast_zero];omega
  | succ n ih =>
    rw [sum,ih];simp only [interval,Int.natCast_succ]
    split <;> omega

theorem point (a x : Int) (n : Nat) (u : Int) (ha : x≤a) (hb : a<x+n) :
    sum (fun i => if i=a then u else 0) x n = u := by
  induction n with
  | zero => simp at hb;omega
  | succ n ih =>
    have z (k : Nat) (h : x+k≤a) : sum (fun i => if i=a then u else 0) x k = 0 := by
      induction k with
      | zero => rfl
      | succ k hk =>
        rw [sum,hk (by omega),if_neg (by omega)];omega
    rw [sum]
    split
    · rw [z _ (by omega)]; omega
    · exact (Int.add_zero _).trans (ih (by omega))

theorem sumAdd (f g : Int → Int) (x : Int) (n : Nat) :
    sum (fun u => f u + g u) x n = sum f x n + sum g x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum,ih];omega
theorem sumSub (f g : Int → Int) (x : Int) (n : Nat) :
    sum (fun u => f u - g u) x n = sum f x n - sum g x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum,ih];omega
def east (x y : Int) : Cell := ⟨x,y,x+y,by omega,by omega⟩
def west (x y : Int) : Cell := ⟨x-1,y,x+y,by omega,by omega⟩
def atX (p : Box) (x : Int) :=
  ((if x=p.b then p.f-p.b-p.c else 0) - (if x=p.a then p.d-(p.e-p.a) else 0))
theorem adjacent (p : Box) (hp : p.ok) (x y : Int) :
    p.ind (west x y)-p.ind (east x y) =
    (if x=p.b then interval p.c (p.f-p.b) y else 0) -
    (if x=p.a then interval (p.e-p.a) p.d y else 0) := by
  unfold Box.ok at hp
  simp only [Box.ind,Box.has,west,east,interval]
  grind

def fits (n : Nat) (p : Box) :=
  -(n:Int)≤p.a ∧ p.b<n ∧ -(n:Int)≤p.c ∧ p.d<n
def variation (w : Int → Int) (n : Nat) (f : Cell → Int) :=
  sum (fun x => w x * sum (fun y => f (west x y)-f (east x y)) (-(n:Int)) (2*n))
    (-(n:Int)) (2*n)
def J (w : Int → Int) (p : Box) :=
  w p.b*(p.f-p.b-p.c) - w p.a*(p.d-(p.e-p.a))
theorem varBox (w : Int → Int) (n : Nat) (p : Box) (hp : p.ok) (fit : fits n p) :
    variation w n p.ind = J w p := by
  unfold fits at fit
  have ok := hp
  unfold Box.ok at ok
  have side (x : Int) : w x*sum (fun y => p.ind (west x y) - p.ind (east x y))
      (-(n:Int)) (2*n) =
      (if x=p.b then w p.b*(p.f-p.b-p.c) else 0) -
      (if x=p.a then w p.a*(p.d-(p.e-p.a)) else 0) := by
    simp only [adjacent p hp,sumSub]
    have nil : sum (fun _ => 0) (-(n:Int)) (2*n) = 0 := by
      generalize 2*n = t
      induction t with
      | zero => rfl
      | succ t ih => rw [sum,ih];rfl
    have right := len p.c (p.f-p.b) (-(n:Int)) (2*n) (by omega) (by omega)
    have left := len (p.e-p.a) p.d (-(n:Int)) (2*n) (by omega) (by omega)
    have hl : sum (interval (p.e-p.a) p.d) (-(n:Int)) (2*n)=p.d-(p.e-p.a) := by omega
    have hr : sum (interval p.c (p.f-p.b)) (-(n:Int)) (2*n)=p.f-p.b-p.c := by omega
    by_cases u : x=p.b
    · subst x; simp only [if_pos,if_neg (show p.b≠p.a by omega),hr,nil];grind
    by_cases v : x=p.a
    · subst x; simp only [if_pos,if_neg u,hl,nil];grind
    simp only [if_neg u,if_neg v,nil];grind
  unfold variation J
  simp only [side]
  rw [sumSub]
  rw [point _ _ _ _ (by omega) (by omega),point _ _ _ _ (by omega) (by omega)]

def agg (f : Box → Int) : List Box → Int
  | [] => 0
  | p::ps => f p + agg f ps
theorem varList (w : Int → Int) (n : Nat) (ps : List Box)
    (hp : ∀ p ∈ ps, p.ok ∧ fits n p) :
    variation w n (fun t => mass t ps) = agg (J w) ps := by
  induction ps with
  | nil =>
    simp only [agg,mass,variation,Int.sub_self]
    have nil (k : Nat) : sum (fun _ => 0) (-(n:Int)) k = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [sum,ih];rfl
    simp only [nil,Int.mul_zero]
  | cons p ps ih =>
    rw [List.forall_mem_cons] at hp
    rw [agg,←ih hp.2,←varBox w n p hp.1.1 hp.1.2]
    have e (x y : Int) : mass (west x y) (p::ps) - mass (east x y) (p::ps) =
        (p.ind (west x y)-p.ind (east x y)) + (mass (west x y) ps - mass (east x y) ps) := by
      simp only [mass];omega
    simp only [variation,e,sumAdd,Int.mul_add]

theorem finiteBox (ps : List Box) : ∃ n, ∀ p ∈ ps, fits n p := by
  induction ps with
  | nil => exact ⟨0,by simp⟩
  | cons p ps ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k+p.a.natAbs+p.b.natAbs+p.c.natAbs+p.d.natAbs+1,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|h
    · unfold fits;omega
    · have := hk _ h;unfold fits at *;omega

theorem valuation {p ps} (hp : Box.ok p) (ok : ∀ q ∈ ps, Box.ok q)
    (cov : Covers p ps) (w : Int → Int) : agg (J w) ps = J w p := by
  obtain ⟨n,f⟩ := finiteBox (p::ps)
  rw [List.forall_mem_cons] at f
  rw [←varList w n ps (fun q h => ⟨ok q h,f.2 q h⟩),←varBox w n p hp f.1]
  exact congrArg (variation w n) (funext cov)
#print axioms valuation
end Poly.Edge
