import Plus.NetRank
import Plus.NetMedian
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {c : Graph} {a b x y z : V}
theorem mat2 (g : Placed p c) (s : c.nodes.Perm [a,x]) :
    c.e=tag (c.adj a x) := by
  have h := matrix g s
  simp only [consTot,nilTot,selfTag g,mirrorTag c a x] at h
  omega
theorem mat3 (g : Placed p c) (s : c.nodes.Perm [a,x,y]) :
    c.e=tag (c.adj a x)+tag (c.adj a y)+tag (c.adj x y) := by
  have h := matrix g s
  simp only [consTot,nilTot,selfTag g,mirrorTag c a x,mirrorTag c a y,mirrorTag c x y] at h
  omega
theorem mat4 (g : Placed p c) (s : c.nodes.Perm [a,x,y,b]) :
    c.e=tag (c.adj a x)+tag (c.adj a y)+tag (c.adj a b)+tag (c.adj x y)+tag (c.adj x b)+tag (c.adj y b) := by
  have h := matrix g s
  simp only [consTot,nilTot,selfTag g,mirrorTag c a x,mirrorTag c a y,mirrorTag c a b,mirrorTag c x y,mirrorTag c x b,mirrorTag c y b] at h
  omega
theorem mat5 (g : Placed p c) (s : c.nodes.Perm [a,x,y,z,b]) :
    c.e=tag (c.adj a x)+tag (c.adj a y)+tag (c.adj a z)+tag (c.adj a b)+tag (c.adj x y)+tag (c.adj x z)+tag (c.adj x b)+tag (c.adj y z)+tag (c.adj y b)+tag (c.adj z b) := by
  have h := matrix g s
  simp only [consTot,nilTot,selfTag g,mirrorTag c a x,mirrorTag c a y,mirrorTag c a z,mirrorTag c a b,mirrorTag c x y,mirrorTag c x z,mirrorTag c x b,mirrorTag c y z,mirrorTag c y b,mirrorTag c z b] at h
  omega

theorem pathEdges (g : Placed p c) (t : NoTriangle c) (sz : c.nodes.length=3) (e : 2≤c.e) :
    ∃a x y,c.nodes.Perm [a,x,y] ∧ c.adj a x ∧ c.adj a y ∧ ¬c.adj x y ∧ c.e=2 := by
  obtain ⟨a,x,y,l,s,i,j,_⟩ := peak2 g (by omega)
  have h := s.length_eq;simp [sz] at h;subst l
  have m : a∈c.nodes := s.mem_iff.mpr (by simp)
  have n : x∈c.nodes := s.mem_iff.mpr (by simp)
  have o : y∈c.nodes := s.mem_iff.mpr (by simp)
  have f := independent g t m n o i j
  exact ⟨_,_,_,s,i,j,f,by rw [mat3 g s,yes i,yes j,no f];decide⟩
theorem dense4 (g : Placed p c) (t : NoTriangle c) (sz : c.nodes.length=4) (e : 4≤c.e) :
    ∃a x y b, c.nodes.Perm [a,x,y,b] ∧ c.e=4 ∧ ¬c.adj a b ∧
      c.adj a x ∧ c.adj a y ∧ c.adj b x ∧ c.adj b y ∧ ¬c.adj x y := by
  obtain ⟨a,x,y,l,r,hx,hy,k⟩ := peak2 g (by omega)
  obtain ⟨b,j,rfl,v⟩ := take1 (l:=l) (n:=0) (by have := r.length_eq;simp at this;omega)
  have := List.eq_nil_of_length_eq_zero v;subst j
  have s := r
  have ma : a∈c.nodes := s.mem_iff.mpr (by simp)
  have mx : x∈c.nodes := s.mem_iff.mpr (by simp)
  have my : y∈c.nodes := s.mem_iff.mpr (by simp)
  have mb : b∈c.nodes := s.mem_iff.mpr (by simp)
  have nxy := independent g t ma mx my hx hy
  have f := mat4 g s
  rw [yes hx,yes hy,no nxy] at f
  have h : ¬c.adj a b := by
    intro i
    rw [yes i,no (independent g t ma mx mb hx i),no (independent g t ma my mb hy i)] at f
    omega
  rw [no h] at f
  have ux := boundsTag (c.adj x b)
  have uy := boundsTag (c.adj y b)
  exact ⟨a,x,y,b,s,by omega,h,hx,hy,
    Graph.mirror (ofTag (P:=c.adj x b) (by omega)),
    Graph.mirror (ofTag (P:=c.adj y b) (by omega)),
    nxy⟩
theorem dense5 (g : Placed p c) (t : NoTriangle c) (sz : c.nodes.length=5) (e : 6≤c.e) :
    ∃a x y z b, c.nodes.Perm [a,x,y,z,b] ∧ c.e=6 ∧ ¬c.adj a b ∧
      c.adj a x ∧ c.adj a y ∧ c.adj a z ∧ c.adj b x ∧ c.adj b y ∧ c.adj b z ∧ ¬c.adj x y ∧ ¬c.adj x z ∧ ¬c.adj y z := by
  obtain ⟨a,q,u,w⟩ := peak g 2 (by rw [sz];omega)
  obtain ⟨x,l1,j1,hx,t1⟩ := pick (l:=q) (c.adj a) (by omega)
  obtain ⟨y,l2,j2,hy,t2⟩ := pick (l:=l1) (c.adj a) (by omega)
  obtain ⟨z,l3,j3,hz,t3⟩ := pick (l:=l2) (c.adj a) (by omega)
  have s := u.trans (.cons a (j1.trans (.cons x (j2.trans (.cons y j3)))))
  obtain ⟨b,j,rfl,v⟩ := take1 (l:=l3) (n:=0) (by have := s.length_eq;simp at this;omega)
  have := List.eq_nil_of_length_eq_zero v;subst j
  have ma : a∈c.nodes := s.mem_iff.mpr (by simp)
  have mx : x∈c.nodes := s.mem_iff.mpr (by simp)
  have my : y∈c.nodes := s.mem_iff.mpr (by simp)
  have mz : z∈c.nodes := s.mem_iff.mpr (by simp)
  have mb : b∈c.nodes := s.mem_iff.mpr (by simp)
  have nxy := independent g t ma mx my hx hy
  have nxz := independent g t ma mx mz hx hz
  have nyz := independent g t ma my mz hy hz
  have f := mat5 g s
  rw [yes hx,yes hy,yes hz,no nxy,no nxz,no nyz] at f
  have h : ¬c.adj a b := by
    intro i
    rw [yes i,no (independent g t ma mx mb hx i),no (independent g t ma my mb hy i),no (independent g t ma mz mb hz i)] at f
    omega
  rw [no h] at f
  have ux := boundsTag (c.adj x b)
  have uy := boundsTag (c.adj y b)
  have uz := boundsTag (c.adj z b)
  exact ⟨a,x,y,z,b,s,by omega,h,hx,hy,hz,
    Graph.mirror (ofTag (P:=c.adj x b) (by omega)),
    Graph.mirror (ofTag (P:=c.adj y b) (by omega)),
    Graph.mirror (ofTag (P:=c.adj z b) (by omega)),
    nxy,nxz,nyz⟩

end Net45
