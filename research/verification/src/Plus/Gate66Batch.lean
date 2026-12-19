import Plus.Gate66Factor
import Plus.Gate66Position
open Ring65
namespace Gate66
set_option maxHeartbeats 1500000

variable {k d : Nat} {t : Shape} {z : Flags} {w : Five}
variable {f : Five → Packet} {ws ex : List Five} {cs : List Cert}

def batch (d : Nat) (f : Five → Packet) (ex : List Five) :
    List Five → List Cert → Bool
  | [],[] => true
  | u::us,c::l => (verifies d (f u) [] c || decide (u∈ex)) && batch d f ex us l
  | _,_ => false

theorem batchSound (q : ∀u,Projected k u t z d (f u))
    (h : batch d f ex ws cs=true) (m : w∈ws) (g : gets k t z w) : w∈ex := by
  induction ws generalizing cs with
  | nil => contradiction
  | cons u us ih =>
    cases cs with
    | nil => simp [batch] at h
    | cons c l =>
      simp only [batch,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
      rcases List.mem_cons.mp m with rfl|b
      · rcases h.1 with a|a
        · exact (screen (q _) (deny a) g).elim
        exact a
      exact ih h.2 b

theorem fromBatch {gate : Five → Bool}
    (q : ∀u,Projected k u t z d (f u))
    (a : ∀{w},gets k t z w → gate w=true)
    (h : batch d f ex ((orders k).filter gate) cs=true) (m : w∈orders k)
    (g : gets k t z w) : w∈ex :=
  batchSound q h (List.mem_filter.mpr ⟨m,a g⟩) g

theorem exceptional {r : Ratios} {c : Cert} {p : Packet}
    (q : Projected k w t z d p) (e : verifies d p r c=true)
    (u : ∀x y X Y,0<y → 0<x → x<2*y → Good k w t z x y →
      Position k w t z x y X Y → Hits r x y → False) : ¬gets k t z w := by
  intro g
  obtain ⟨x,y,X,Y,b,a,j,m,o⟩ := existsPosition g
  exact u x y X Y b a j m o (sound e a b j (q x y X Y o))

#print axioms batchSound
#print axioms exceptional
end Gate66
