import Plus.Work69Neighbors
import Plus.Work69Arithmetic
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

def start (p : Box) : D → V
  | E => ⟨p.e-p.c,p.c⟩
  | N => ⟨p.b,p.c⟩
  | L => ⟨p.b,p.f-p.b⟩
  | W => ⟨p.f-p.d,p.d⟩
  | S => ⟨p.a,p.d⟩
  | R => ⟨p.a,p.e-p.a⟩

def length (p : Box) : D → Int
  | E => p.b+p.c-p.e
  | N => p.f-p.b-p.c
  | L => p.b+p.d-p.f
  | W => p.f-p.a-p.d
  | S => p.a+p.d-p.e
  | R => p.e-p.a-p.c

def sideAt (p : Box) (v : V) (d : D) := p.has (A v d) ∧ ¬p.has (B v d)
def Inner (s : Int) (p : Box) :=
  ∀v d,sideAt p v d → (hex s).has (B v d)

theorem begins (h : p.ok) (b : 0<length p d) : sideAt p (start p d) d := by
  cases d <;> simp only [length,start,sideAt,A,B,Box.has,Box.ok,nxt,rev] at * <;> omega

theorem hasLength (h : sideAt p v d) : 0<length p d := by
  cases d <;> simp only [length,sideAt,A,B,Box.has,nxt,rev] at * <;> omega

theorem notSquare (u : Floor69.Range k) (g : Dissection s k ps) (m : p∈ps) {t : Int}
    (a : 0<t) : p.area≠t^2 := by
  intro e
  have h := g.areas p m
  rw [count_area _ (g.valid _ m),e] at h
  have l := g.side
  have z := u.1
  have f : t<s := by
    apply Classical.byContradiction;intro no
    have i := Int.mul_le_mul_of_nonneg_right (by omega : s≤t) (Int.le_of_lt l)
    have j := Int.mul_le_mul_of_nonneg_left (by omega : s≤t) (Int.le_of_lt a)
    have w := Int.mul_le_mul_of_nonneg_right (by omega : (7:Int)≤k)
      (Int.le_of_lt (Int.mul_pos a a))
    have := Int.mul_pos a a
    grind
  exact Floor69.shortMass (m:=1) u l a (by omega) (by simp;grind)

noncomputable def sides (p : Box) := tot dirs (fun d => tag (0<length p d))

theorem smallBox (ok : p.ok) (h : sides p<4) : p.area=(p.b-p.a)^2 := by
  have e : (p.e=p.a+p.c ∧ p.f=p.b+p.c ∧ p.f=p.a+p.d) ∨
      (p.f=p.b+p.d ∧ p.e=p.b+p.c ∧ p.e=p.a+p.d) := by
    simp only [sides,dirs,consTot,nilTot,length,tag,Box.ok] at h ok
    omega
  unfold Box.area
  rcases e with e|e <;> grind

theorem atLeastFour (u : Floor69.Range k) (g : Dissection s k ps)
    (m : p∈ps) : 4≤sides p :=
  Int.le_of_not_gt (fun z => notSquare u g m (Int.sub_pos.mpr (g.valid _ m).1)
    (smallBox (g.valid _ m) z))

end Dual69
