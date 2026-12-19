import Plus.Work69Shut
import Plus.Work69PocketPara
import Plus.Work69PocketTrap
import Plus.Work69Orders
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Crown69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Ring65

def Prominent (s : Int) (q : Charges) :=
  30*s^2≤9*q.center ∨ 30*s^2≤9*q.bottom ∨ 30*s^2≤9*q.right ∨
    30*s^2≤9*q.top ∨ 30*s^2≤9*q.left

def WeightData (s : Int) (q : Charges) := ∃w∈choices,q.assign s 9 w

theorem bigFee {a : Int} {n : Nat} (p : 0<s) (e : Fee s 9 n a)
    (h : 30*s^2≤9*a) : 5≤n := by
  have z := e.2.2
  change 9*a=6*(n:Int)*s^2 at z
  have f : 0<s^2 := by rw [Int.pow_succ,Int.pow_one];exact Int.mul_pos p p
  have b : (30:Int)≤6*n := Int.le_of_mul_le_mul_right (by omega : 30*s^2≤6*n*s^2) f
  omega

theorem orderOf {q : Charges} (p : 0<s) (h : Prominent s q) (b : q.balance s 9) :
    WeightData s q := by
  obtain ⟨w,m,r⟩ := Balance.orders b
  refine ⟨w,uniqueFive ((orderMem _).mp m) ?_,r⟩
  rcases h with e|e|e|e|e
  · exact .inl (bigFee p r.1 e)
  · exact .inr (.inl (bigFee p r.2.1 e))
  · exact .inr (.inr (.inl (bigFee p r.2.2.1 e)))
  · exact .inr (.inr (.inr (.inl (bigFee p r.2.2.2.1 e))))
  exact .inr (.inr (.inr (.inr (bigFee p r.2.2.2.2 e))))

def rawData (s : Int) (j e f g h : D) (a b c d : Int) : Charges :=
  let t := lastX j b c d
  let v : V := ⟨a,b⟩
  let w : V := ⟨t,b⟩
  let x : V := ⟨c,d⟩
  let y : V := ⟨a,d⟩
  ⟨(t+c-2*a)*(d-b),value s v w E e f,
    value s w x j f g,value s x y W g h,value s y v S h e⟩

variable {r₁ r₂ r₃ r₄ : D}

theorem decode (m : Pocket s 9 j r₁ r₂ r₃ r₄) (t : Tile s j r₁ r₂ r₃ r₄)
    (o : KnownSides j r₁ r₂ r₃ r₄) :
    ∃a b c d,Ring65.Range s j a b c d ∧ WeightData s (rawData s j r₁ r₂ r₃ r₄ a b c d) := by
  obtain ⟨F,v,w,x,y,f,g⟩ := m
  have h := g.inside t.1.1
  have u := t.2 _ _ _ _ h
  have i := g.paid t.1
  have b := fees g.meter.pos i u
  have j0 := Floor69.heavy f g.meter.loc u (fun _ e => (i _ e).1) (allShut g t.1)
  have c : Prominent s ⟨(center v w x).area,(region s v w E r₁ r₂).area,
      (region s w x j r₂ r₃).area,(region s x y W r₃ r₄).area,
      (region s y v S r₄ r₁).area⟩ := by
    obtain ⟨q,n,k⟩ := j0
    simp only [faces,List.mem_cons,List.not_mem_nil,or_false] at n
    unfold Prominent
    rcases n with rfl|rfl|rfl|rfl|rfl <;> grind
  have e := orderOf g.meter.pos c b
  obtain ⟨a,q,l,p⟩ := h.coords
  refine ⟨_,_,_,_,a,?_⟩
  rw [p,evaluate h.a h.b h.ab o.1,evaluate h.b h.c h.bc o.2.1,
    evaluate h.c h.z h.cz o.2.2.1,evaluate h.z h.a h.za o.2.2.2,q,l] at e
  exact e

end Crown69
