import Plus.NetLeaves
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {c : Graph} {a b x y z : V}
theorem allNeighbors (g : Placed p c) (m : c.nodes.Perm [a,x,y,z,b]) (d : c.deg a≤3)
    (k : ¬c.adj a b) (h : c.adj a x) (i : c.adj a y) (j : c.adj a z) :
    Neighbors c a x y z := by
  have t : c.num a=3 := by
    rw [Graph.num,sumPerm m];simp only [consTot,nilTot,selfTag g,yes h,yes i,yes j,no k];decide
  have u : c.num a=c.deg a := by have := numBound g a;omega
  intro v;constructor
  · rintro ⟨l,r⟩
    have n := m.mem_iff.mp (noExtra g u r)
    have e : v≠a := by intro w;subst v;exact noSelf g _ ⟨_,r⟩
    have f : v≠b := by intro w;subst v;exact k ⟨_,r⟩
    simpa [e,f] using n
  rintro (rfl|rfl|rfl) <;> assumption

theorem excludeFive (g : Placed p c) (t : NoTriangle c)
    (ang : ∀v∈c.nodes,star (c.wall v)) (sz : c.nodes.length=5) (e : 6≤c.e) (r : c.r≤3) :
    False := by
  obtain ⟨a,x,y,z,b,s,l,h,i,j,k,u,v,w,_⟩ := dense5 g t sz e
  have ma : a∈c.nodes := s.mem_iff.mpr (by simp)
  have mb : b∈c.nodes := s.mem_iff.mpr (by simp)
  have d : a≠b := by intro q;subst b;have := s.nodup_iff.mp g.nv;simp at this
  have da : c.deg a≤3 := by have := degSlack g ma;omega
  have db : c.deg b≤3 := by have := degSlack g mb;omega
  have k' : c.nodes.Perm [b,x,y,z,a] := by
    apply s.trans
    exact (List.perm_middle (a:=b) (l₁:=[a,x,y,z]) (l₂:=[])).trans
      (.cons b (List.perm_middle (a:=a) (l₁:=[x,y,z]) (l₂:=[])).symm)
  exact noBipartite g t ang d ma mb (x:=x) (y:=y) (z:=z)
    (s.mem_iff.mpr (by simp)) (s.mem_iff.mpr (by simp)) (s.mem_iff.mpr (by simp))
    (allNeighbors g s da h i j k) (allNeighbors g k' db (fun l => h (Graph.mirror l)) u v w)

def DoubleY (c : Graph) :=
  ∃a b,c.nodes.Perm [a,b] ∧ c.adj a b ∧ c.deg a=3 ∧ c.deg b=3 ∧
    Fork (c.wall a) ∧ Fork (c.wall b)
def Mixed (c : Graph) :=
  ∃a b,c.nodes.Perm [a,b] ∧ c.adj a b ∧ c.deg a=3 ∧ c.deg b=4
def Path3 (c : Graph) :=
  ∃a x y,c.nodes.Perm [a,x,y] ∧ c.adj a x ∧ c.adj a y ∧ ¬c.adj x y ∧
    c.deg a=3 ∧ c.deg x=3 ∧ c.deg y=3
def Cycle4 (c : Graph) :=
  ∃a x y b,c.nodes.Perm [a,x,y,b] ∧ c.adj a x ∧ c.adj a y ∧ c.adj b x ∧ c.adj b y ∧
    ¬c.adj a b ∧ ¬c.adj x y ∧ c.deg a=3 ∧ c.deg x=3 ∧ c.deg b=3 ∧ c.deg y=3

theorem twoNodes (g : Placed p c) (h : Clean c) (k : ∀v∈c.nodes,star (c.wall v))
    (sz : c.nodes.length=2) : DoubleY c ∧ c.cost=3 := by
  obtain ⟨a,r,f,i⟩ := take1 (n:=1) sz
  obtain ⟨b,l,j,q⟩ := take1 (n:=0) i
  have := List.eq_nil_of_length_eq_zero q;subst l;subst r
  have ma : a∈c.nodes := by simp [f]
  have mb : b∈c.nodes := by simp [f]
  have u : Only c a b := by
    intro x m w;have := noSelf g a;rw [f] at m;grind
  have v : Only c b a := by
    intro x m w;have := noSelf g b;rw [f] at m;grind
  have ka := k _ ma;have kb := k _ mb
  have wa := doubleBend g h ma mb kb u v;have wb := doubleBend g h mb ma ka v u
  have da := forkDegree g ma wa;have db := forkDegree g mb wb
  obtain ⟨_,x,r,n,_⟩ := unfinished g h ma ka
  have := u x n ⟨_,r⟩;subst x
  have s : c.nodes.Perm [a,b] := by rw [f]
  have ab : c.adj a b := ⟨_,r⟩
  refine ⟨⟨_,_,s,ab,da,db,forkOf ka wa,forkOf kb wb⟩,?_⟩
  have t := handshake g;rw [f,consTot,consTot,nilTot,da,db] at t
  have l := mat2 g s;rw [yes ab] at l
  have w := partition c;unfold Graph.cost;omega

end Net45
