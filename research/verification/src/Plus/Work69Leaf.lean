import Plus.Work69Delta
import Plus.Work69Location
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Floor69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

theorem outArms (a : Atlas (hex s) ps cs) (m : c∈cs) (h : Clean c)
    (x : v∈c.nodes) (y : w∈c.nodes) (l : c.link v d w)
    (f : Only c v w) (g : Only c w v) (n : Net45.Fork (c.wall v)) :
    Arms (gate ps) v d := by
  have b := doubleBend (a.placed _ m) h x y (a.angular m y) f g
  have p := forkLegs n b (Graph.hereLink l)
  have arm {i : D} (k : c.wall v i) (o : i≠d) : Beam (gate ps) v i :=
    beamOf a m (leafOther (a.placed _ m) x (Graph.turnLink l) f k (by rwa [flipDir]))
  exact ⟨arm p.1 (by cases d <;> decide),arm p.2 (by cases d <;> decide)⟩

theorem doubleWalls (a : Atlas (hex s) ps cs) (m : c∈cs)
    (h : Clean c) (q : DoubleY c) :
    ∃v w d,Deep (hex s) v ∧ Deep (hex s) w ∧ Wall (gate ps) v d w ∧
      Arms (gate ps) v d ∧ Arms (gate ps) w (rev d) := by
  obtain ⟨v,w,l,⟨d,k⟩,_,_,f,g⟩ := q
  have p := a.placed _ m
  have x : v∈c.nodes := l.mem_iff.mpr (by simp)
  have y : w∈c.nodes := l.mem_iff.mpr (by simp)
  have r : Only c v w := by
    intro z t j
    have n := noSelf p v
    have := l.mem_iff.mp t
    simp at this;grind
  have t : Only c w v := by
    intro z u j
    have n := noSelf p w
    have := l.mem_iff.mp u
    simp at this;grind
  exact ⟨v,w,d,p.core v x,p.core w y,linkWall a m k,outArms a m h x y k r t f,
    outArms a m h y x (Graph.turnLink k) t r g⟩

theorem reorder {ds : List Graph} (a : Atlas (hex s) ps cs) (e : cs.Perm ds) :
    Atlas (hex s) ps ds := by
  refine ⟨a.toDivision,e.nodup_iff.mp a.distinct,fun _ m => a.placed _ (e.mem_iff.mpr m),
    ?_,fun _ m _ n => a.uniqueRay _ (e.mem_iff.mpr m) _ (e.mem_iff.mpr n),
    fun _ m _ n => a.uniqueSite _ (e.mem_iff.mpr m) _ (e.mem_iff.mpr n)⟩
  intro v d;simpa only [e.mem_iff] using a.trace v d

end Floor69
