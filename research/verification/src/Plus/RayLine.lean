import Plus.RayStar
open Poly
namespace HalfNet
open D
set_option maxHeartbeats 2600000
variable {ps : List Box} {v w : V} {s : Int} {wide : Bool} {p q : Box} {d : D}

def travel (v : V) (d : D) (i : Int) : V := match d with
  | E => ⟨v.x+i,v.y⟩
  | W => ⟨v.x-i,v.y⟩
  | N => ⟨v.x,v.y+i⟩
  | S => ⟨v.x,v.y-i⟩
  | L => ⟨v.x-i,v.y+i⟩
  | R => ⟨v.x+i,v.y-i⟩
def delay (p : Box) (v : V) : D → Int
  | E => max 0 (max (p.a-v.x) (p.e-v.z))
  | W => max 0 (max (v.x-p.b) (v.z-p.f))
  | N => max 0 (max (p.c-v.y) (p.e-v.z))
  | S => max 0 (max (v.y-p.d) (v.z-p.f))
  | L => max 0 (max (v.x-p.b) (p.c-v.y))
  | R => max 0 (max (p.a-v.x) (v.y-p.d))

theorem witness (u : p.ok) (f : ¬stopAt v d p) :
    0≤delay p v d ∧ both p (travel v d (delay p v d)) d := by
  cases d <;> simp only [Box.ok,stopAt,both,A,B,nxt,rev,Box.has,travel,delay,V.z] at * <;> omega

theorem crossed (a : deep s wide v) (g : withinWin s wide p) {i : Int} (l : 0<i)
    (h : both p (travel v d i) d) : deep s wide (travel v d i) ∧ toward v d (travel v d i) := by
  cases wide <;> cases d <;> simp only [deep,withinWin,interior,bounds,toward,both,A,B,nxt,rev,Box.has,travel,V.z] at * <;> (try simp) <;> omega

theorem back (h : both p w d) (g : p.has (A w (rev d)) ∨ p.has (B w (rev d))) :
    both p w (rev d) := by
  cases d <;> simp only [both,A,B,nxt,rev,Box.has] at * <;> omega

theorem along {i : Int} : both p (travel v d i) (rev d) ↔ both p (travel v d (i-1)) d := by
  cases d <;> simp only [both,A,B,nxt,rev,Box.has,travel] <;> omega

theorem entry (b : Mesh s wide ps) (a : deep s wide w) (hp : p∈ps)
    (e : both p w d) (r : ray ps w (rev d)) : joint ps w := by
  obtain ⟨u,g⟩ := inWinBoth a (rev d)
  obtain ⟨q,l,x⟩ := b.cover _ u
  obtain ⟨t,m,y⟩ := b.cover _ g
  refine ⟨p,q,t,⟨hp,atEnd _ e.1⟩,⟨l,atEnd _ x⟩,⟨m,atEnd _ y⟩,?_,?_,?_⟩
  · intro z;subst q;exact r _ hp (back e (.inl x))
  · intro z;subst t;exact r _ hp (back e (.inr y))
  intro z;subst t;exact r _ l ⟨x,y⟩

def junction (s : Int) (wide : Bool) (ps : List Box) (w : V) := deep s wide w ∧ joint ps w

theorem transition (b : Mesh s wide ps) (a : deep s wide v) (r : ray ps v d)
    {i : Nat} (hp : p∈ps) (e : both p (travel v d i) d) :
    ∃ w, toward v d w ∧ junction s wide ps w := by
  induction i generalizing p with
  | zero =>
    have u : travel v d (0:Nat) = v := by cases d <;> simp [travel]
    rw [u] at e
    exact False.elim (r _ hp e)
  | succ i ih =>
    let w := travel v d (i+1:Nat)
    obtain ⟨l,f⟩ := crossed a (b.inside _ hp) (by omega) e
    by_cases g : ray ps w (rev d)
    · exact ⟨w,f,l,entry b l hp e g⟩
    obtain ⟨q,y,z⟩ := notRay g
    apply ih y
    unfold w at z
    have := along.mp z
    rwa [show ((i+1:Nat):Int)-1=i by omega] at this

theorem extend (b : Mesh s wide ps) (a : deep s wide v) (r : ray ps v d) :
    runs ps v d ∨ ∃ w, toward v d w ∧ junction s wide ps w := by
  by_cases h : ∃ w, toward v d w ∧ junction s wide ps w
  · exact .inr h
  left;intro p y
  by_cases k : stopAt v d p
  · exact k
  obtain ⟨u,e⟩ := witness (b.ok _ y) k
  have g := transition (i:=(delay p v d).toNat) b a r y
  rw [Int.toNat_of_nonneg u] at g
  exact False.elim (h (g e))

#print axioms extend
end HalfNet
