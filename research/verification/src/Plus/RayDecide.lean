import Plus.RayOrigin
import Plus.RayTriple
open Poly
namespace HalfNet
open D
set_option maxHeartbeats 2000000
variable {ps : List Box} {v w u : V} {s : Int} {wide : Bool} {p q : Box} {d : D}

theorem rests (b : Mesh s wide ps) (f : junction s wide ps v) (g : junction s wide ps w)
    (r : toward v d w) (e : D) (y : ray ps v e) (n : d≠e) : runs ps v e := by
  rcases extend b f.1 y with t|⟨u,x,h⟩
  · exact t
  have := atMostTwo b f.2 g.2 h.2 (away r) (away x)
  subst u
  exact False.elim (n (sameDir r x))

theorem collision (b : Mesh s wide ps) (f : junction s wide ps v) (g : junction s wide ps w)
    (r : toward v d w) (n : ¬star (runs ps v)) :
    ¬runs ps v d := by
  obtain ⟨e,u,h,l,k⟩ := obstruction b f n
  have := atMostTwo b f.2 g.2 l.2 (away r) (away h)
  subst u
  rwa [sameDir r h]

theorem char (b : Mesh s wide ps) (f : junction s wide ps v) (g : junction s wide ps w)
    (r : toward v d w) (n : ¬star (runs ps v)) (m : ¬star (runs ps w)) :
    fan (runs ps v) d :=
  arms (around b f.2) n (rests b f g r)
    (fun h => collision b g f (backward r) m (through b g.2 f.2 (backward r) h))

def bridge (ps : List Box) (v w : V) (d : D) :=
  ∀ p∈ps, stopAt v d p ∨ stopAt w (rev d) p

theorem beam (b : Mesh s wide ps) (a : joint ps v) (c : joint ps w)
    (g : toward v d w) : bridge ps v w d := by
  intro p m
  obtain ⟨q,f,k,l,r⟩ := another b a c p
  have t := b.sep _ m _ f k
  have h := b.ok _ m
  cases d <;> simp only [touch,split,toward,V.z,stopAt,rev,Box.ok] at * <;> omega

def Cross (s : Int) (wide : Bool) (ps : List Box) (v w : V) (d : D) :=
  deep s wide v ∧ deep s wide w ∧ toward v d w ∧ fan (runs ps v) d ∧
    fan (runs ps w) (rev d) ∧ bridge ps v w d

abbrev crossing (s : Int) := Cross s false

theorem classify (b : Board s ps) (nt : ∀ p∈ps,p.area≠3*s^2) :
    chord s ps ∨ (∃ v, interior s v ∧ star (runs ps v)) ∨
    ∃ v w d, crossing s ps v w d := by
  rcases any b nt with g|⟨v,f⟩
  · exact .inl g
  right
  by_cases n : star (runs ps v)
  · exact .inl ⟨v,f.1,n⟩
  obtain ⟨d,w,r,g,_⟩ := obstruction b f n
  by_cases m : star (runs ps w)
  · exact .inl ⟨w,g.1,m⟩
  exact .inr ⟨v,w,d,f.1,g.1,r,char b f g r n m,char b g f (backward r) m n,beam b f.2 g.2 r⟩

theorem flip {d : D} (g : Cross s wide ps v w d) : Cross s wide ps w v (rev d) := by
  have y : rev (rev d)=d := by cases d <;> rfl
  obtain ⟨a,b,r,f,t,c⟩ := g
  refine ⟨b,a,backward r,t,by rw [y];exact f,?_⟩
  intro p m;rw [y];exact (c p m).symm
#print axioms classify
end HalfNet
