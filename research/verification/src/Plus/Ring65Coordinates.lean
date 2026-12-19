import Plus.Ring65Evaluate
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

def KnownSides (j a b c z : D) := Known E a b ∧ Known j b c ∧ Known W c z ∧ Known S z a
def lastX (j : D) (b c d : Int) : Int := if j=N then c else c+d-b

/-- Strict conditions on four integers. The lower base extends to
c in the parallelogram and to c+d-b in the trapezoid. -/
def Range (s : Int) (j : D) (a b c d : Int) :=
  a<c ∧ b<d ∧ -s<a ∧ lastX j b c d<s ∧ -s<b ∧ d<s ∧ -s<a+b ∧ c+d<s

def Fee (s : Int) (k i : Nat) (a : Int) := 0<i ∧ i<k ∧ (k:Int)*a=6*i*s^2
def Balance (s : Int) (k : Nat) (q a b c d : Int) :=
  ∃i j l m n : Nat,i+j+l+m+n=k ∧ Fee s k i q ∧ Fee s k j a ∧ Fee s k l b ∧
    Fee s k m c ∧ Fee s k n d

def Raw (s : Int) (k : Nat) (j e f g h : D) (a b c d : Int) :=
  let t := lastX j b c d
  let v : V := ⟨a,b⟩
  let w : V := ⟨t,b⟩
  let x : V := ⟨c,d⟩
  let y : V := ⟨a,d⟩
  Balance s k ((t+c-2*a)*(d-b)) (value s v w E e f)
    (value s w x j f g) (value s x y W g h) (value s y v S h e)

theorem Inside.coords (g : Inside s v w x y j) :
    Range s j v.x v.y x.x x.y ∧ w=⟨lastX j v.y x.x x.y,v.y⟩ ∧ y=⟨v.x,x.y⟩ ∧
    (center v w x).area=(lastX j v.y x.x x.y+x.x-2*v.x)*(x.y-v.y) := by
  cases v;cases w;cases x;cases y
  obtain ⟨_,_,_,_,_,_,_,_,rfl|rfl⟩ := g <;>
    simp [Deep,hex,V.z,toward,Range,lastX,center,Box.area] at * <;> grind

theorem System.raw (g : System s k j r₁ r₂ r₃ r₄) (o : KnownSides j r₁ r₂ r₃ r₄) :
    ∃a b c d,Range s j a b c d ∧ Raw s k j r₁ r₂ r₃ r₄ a b c d := by
  obtain ⟨v,w,x,y,h,_,_,t⟩ := g
  obtain ⟨u,q,l,p⟩ := h.coords
  refine ⟨_,_,_,_,u,?_⟩
  unfold Weights Charge at t
  rw [p,evaluate h.a h.b h.ab o.1,evaluate h.b h.c h.bc o.2.1,
    evaluate h.c h.z h.cz o.2.2.1,evaluate h.z h.a h.za o.2.2.2,q,l] at t
  exact t
#print axioms System.raw

end Ring65
