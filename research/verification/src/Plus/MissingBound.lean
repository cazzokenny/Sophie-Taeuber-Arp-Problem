import Plus.MissingCorner
import Plus.MissingBins
import Plus.ZigClear
open Poly
namespace Shapes10
set_option maxHeartbeats 1300000

def G (N : Nat) := span (2*N)
def Scale (A N : Nat) := A≤N^2 ∧ ∀ n, n<N → n^2<A
def Limit (N : Nat) := 6*N*(G N)^2
variable {A N m n x : Nat} {p q : Box}

theorem rounded (A : Nat) : ∃ N, Scale A N := by
  have h : A≤(A+1)^2 := by rw [Nat.pow_two,Nat.add_mul,Nat.one_mul];omega
  obtain ⟨N,l,r⟩ := Zig.minimum (P:=fun k => A≤k^2) ⟨_,h⟩
  exact ⟨N,l,fun k b => Nat.lt_of_not_ge (r k b)⟩

theorem scaleBound (g : Scale A N) (a : 0<A) : 0<N ∧ N^2≤4*A := by
  have n : 0<N := by
    by_cases h : N=0
    · have := g.1;simp [h] at this;omega
    omega
  refine ⟨n,?_⟩
  by_cases h : N=1
  · rw [h];simp;omega
  have t := g.2 (N-1) (by omega)
  have u := Nat.pow_le_pow_left (show N≤2*(N-1) by omega) 2
  rw [Nat.mul_pow] at u;omega

theorem shortBound (u : x≤m) (v : m≤n) (s : A≤N^2)
    (w : 2*A+x^2=2*m*n) : m≤2*N := by
  have f := Nat.pow_le_pow_left u 2
  have g := Nat.mul_le_mul_left (2*m) v
  rw [show 2*m*m=2*m^2 by grind] at g
  by_cases l : 2*N<m
  · have h := Nat.pow_lt_pow_left l (by decide : 2≠0)
    rw [Nat.mul_pow] at h;omega
  omega

def Identifies (A : Nat) (p : Box) (l : Label (2*N)) :=
  ∃ m n x : Nat, 0<m ∧ Cong p (Frame m n x) ∧ 2*A+x^2=2*m*n ∧
     Marks (2*(A:Int)) x m l

theorem tagShape (o : p.ok) (g : Absent p) (w : p.area=2*(A:Int)) (s : A≤N^2) :
    ∃ l : Label (2*N), Identifies A p l := by
  obtain ⟨m,n,x,f,u,v,c,t⟩ := normal o g
  rw [w] at t
  have e : 2*A+x^2=2*m*n := by
    apply Int.ofNat_inj.mp
    simpa only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.ofNat_eq_natCast] using t
  have d : (m:Int)∣2*(A:Int)+(x:Int)^2 := ⟨2*n,by rw [t];grind⟩
  obtain ⟨l,b⟩ := labelExists d f u (shortBound u v s e)
  exact ⟨l,m,n,x,f,c,e,b⟩

theorem oneShape {l : Label (2*N)} (h : Identifies A p l) (g : Identifies A q l) :
    Cong p q := by
  obtain ⟨m,n,x,f,c,e,b⟩ := h
  obtain ⟨m',n',x',_,c',e',b'⟩ := g
  obtain ⟨rfl,rfl⟩ := readLabel b b'
  have w := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide) f) (e.symm.trans e')
  subst n'
  exact c.trans c'.symm

theorem byLabels {α β : Type} {R : α → α → Prop} {B : Nat} (cap : Band.Size β B)
    (mark : α → β → Prop) (read : ∀ a b l, mark a l → mark b l → R a b)
    {xs : List α} (all : ∀ p∈xs, ∃ l, mark p l)
    (d : xs.Pairwise (fun p q => ¬ R p q)) : xs.length≤B := by
  classical
  have e : ∃ ls : List β, ls.length=xs.length ∧ ls.Nodup ∧
      ∀ l∈ls, ∃ p∈xs,mark p l := by
    induction xs with
    | nil => exact ⟨[],by simp⟩
    | cons a xs ih =>
      obtain ⟨k,g⟩ := List.forall_mem_cons.mp all
      obtain ⟨l,h⟩ := k
      obtain ⟨z,t⟩ := List.pairwise_cons.mp d
      obtain ⟨ls,len,nd,u⟩ := ih g t
      refine ⟨l::ls,by simp [len],List.nodup_cons.mpr ⟨?_,nd⟩,?_⟩
      · intro r
        obtain ⟨b,w,j⟩ := u l r
        exact z b w (read a b l h j)
      intro i r
      rcases List.mem_cons.mp r with rfl | y
      · exact ⟨a,List.mem_cons_self,h⟩
      obtain ⟨b,w,j⟩ := u i y
      exact ⟨b,List.mem_cons_of_mem _ w,j⟩
  obtain ⟨ls,w,y,_⟩ := e
  rw [←w];exact cap.pigeon y

/-- Study 10, Theorem 1. No squarefreeness assumption and no
    hypothesis about adjacency or an ambient partition. -/
theorem missing {xs : List Box} (s : A≤N^2)
    (ok : ∀ p∈xs, p.ok ∧ Absent p ∧ p.area=2*(A:Int))
    (d : xs.Pairwise (fun p q => ¬ Cong p q)) : xs.length≤Limit N := by
  rw [show Limit N=3*(2*N)*(span (2*N))^2 by unfold Limit G;grind]
  apply byLabels (room (2*N)) (Identifies A) (fun _ _ _ h g => oneShape h g) _ d
  intro p m
  obtain ⟨u,w,e⟩ := ok p m
  exact tagShape u w e s
end Shapes10
