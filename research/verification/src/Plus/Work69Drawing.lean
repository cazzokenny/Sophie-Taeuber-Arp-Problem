import Plus.Work69Linked
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Dual69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Weave
variable {e r : Net45.Edge} {p' q' : Box}

/-- Input constraints for the disk search. No assumption about a disk
enumerator, its coverage, or arithmetic elimination enters this record. -/
structure Data (s : Int) (k : Nat) (ps : List Box) (c : Graph) (f : V → Box) : Prop where
  placed : Atlas (hex s) ps [c]
  regular : Regular c
  joined : Floor69.Joined s ps
  ranges : 4≤c.r ∧ c.r≤k ∧ c.g=(k:Int)-c.r ∧ c.e=c.nodes.length+(k:Int)-c.r-1
  junctions : (c.nodes.length:Int)≤2*k-c.r-2 ∧ 2*k-c.r-2≤4*(c.nodes.length:Int)
  ring : Cycle s ps
  boundary : outerCount s ps=c.r ∧ innerCount s ps=c.g
  actual : Linked ps Neighbors
  contact : ∀p∈ps,∀q∈ps,Neighbors p q ↔ ∃e∈c.edges,JoinsPair p q e
  unique : ∀p∈ps,∀q∈ps,∀e∈c.edges,∀r∈c.edges,JoinsPair p q e → JoinsPair p q r → e=r
  sizes : ∀v∈c.nodes,valence ps v=c.deg v ∧ 3≤valence ps v ∧ valence ps v≤6
  core : ∀p∈ps,Core s p → 4≤degree ps p
  centers : Fans ps c f
  fan : ∀v∈c.nodes,diagonals ps (f v) v=valence ps v-3
  gap : ∀p∈ps,∀q∈ps,Added c f p q → ¬Neighbors p q
  enlarged : Linked ps (Adj c f)
  degrees : ∀p∈ps,degree ps p≤augDegree ps c f p ∧ augDegree ps c f p≤(k:Int)-1
  edges : tot ps (degree ps)=2*(c.nodes.length+(k:Int)-1)
  triangleCount : triangles ps c=2*k-c.r-2
  augmentedCount : tot ps (augDegree ps c f)=2*(3*k-c.r-3)

theorem extract (u : Floor69.Range k) (g : Dissection s k ps) :
    ∃c f,Data s k ps c f := by
  obtain ⟨c,a,d,l,r,h,_,e⟩ := Floor69.network u g
  obtain ⟨f,b⟩ := chooseFans a
  have w := Floor69.joined u g
  have y := budgets g a
  refine ⟨c,f,a,d,w,⟨l,r,h,e⟩,junctionCaps g a,cycle g w,counts g a w,connected a.toDivision,
    fun _ m _ n => touching a m n,fun _ m _ n _ i _ j => oneSegment a m n i j,
    fun _ i => sectors a i,fun _ m t => innerDegree u g m t.inner,b,?_,?_,augLinked a f,?_,
    y.2.2.2,y.2.2.1,augCount g a b⟩
  · intro v i
    exact fanCount a i (b _ i).1 (b _ i).2
  · rintro p m q n ⟨v,_,_,t⟩
    exact unused a.toDivision m n t
  intro p m
  refine ⟨augGe _ _ _ _,?_⟩
  rw [←g.count]
  exact degBound (r:=Adj c f) a.toDivision.nodup m (fun x => x.distinct rfl)

theorem seven (g : Dissection s 7 ps) : ∃c f,Data s 7 ps c f :=
  extract (by unfold Floor69.Range;decide) g

theorem eight (g : Dissection s 8 ps) : ∃c f,Data s 8 ps c f :=
  extract (by unfold Floor69.Range;decide) g

theorem nine (g : Dissection s 9 ps) : ∃c f,Data s 9 ps c f :=
  extract (by unfold Floor69.Range;decide) g

#print axioms extract
#print axioms seven
#print axioms eight
#print axioms nine

end Dual69
