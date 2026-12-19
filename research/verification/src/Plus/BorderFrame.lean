import Plus.MateOrders
open Poly Poly.Edge Rail20
namespace Border19
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {p m : Nat} {s k t a b x y u v r z i j n w : Int} {ps ds : List Box} {q C D : Box} {c : Cell}


/-- Tail convention: the prescribed tile is listed first. All lengths
and levels are integers after a common dilation. t is the lower z level. -/
def cap (s k t : Int) : Box := ⟨-s,k,t-k,s,t,k⟩
def bot (q : Box) := q.b+q.c-q.e
def tip (q : Box) := q.f-q.a-q.d
def loss (q : Box) := bot q-tip q
def tiles (s k t : Int) (ps : List Box) := cap s k t :: ps

structure Setup (p m : Nat) (s k t : Int) (ps : List Box) : Prop where
  grid : EqualGrid s p (tiles s k t ps)
  size : 5≤p
  small : p=3*m+1 ∨ p=3*m+2
  unit : (p:Int)*(s-k)=3*m*s
  sign : ∀ q∈ps,para q ∨ 0<loss q

theorem diff (q : Box) : lengthDiff q= -loss q := by
  simp only [lengthDiff,J,Int.one_mul,loss,bot,tip];omega

theorem parZero (v : q.ok) (h : para q) : loss q=0 := by
  have j := (parValues 0 q v h).1;rw [diff] at j;omega

theorem clipArea (q : Box) :
    q.area=2*(q.b-q.a)*(q.f-q.e)-bot q^2-tip q^2 := by
  unfold Box.area bot tip;grind

theorem pinArea (s k t : Int) :
    (cap s k t).area=2*(s+k)*(k-t)-k^2 := by
  rw [clipArea];unfold bot tip cap;dsimp;grind

theorem leAgg {F G : Box → Int} (h : ∀ q∈ps,F q≤G q) :
    agg F ps≤agg G ps ∧ (agg F ps=agg G ps → ∀ q∈ps,F q=G q) := by
  induction ps with
  | nil => simp [agg]
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨i,j⟩ := ih h.2
    have := h.1
    rw [agg,agg];refine ⟨by omega,fun t => List.forall_mem_cons.mpr ⟨by omega,j (by omega)⟩⟩

theorem aggZero (ps : List Box) : agg (fun _ => 0) ps=0 := by induction ps <;> simp_all [agg]

theorem oneLoss (n : q∈ps) (h : ∀ q∈ps,0≤loss q) : loss q≤agg loss ps := by
  induction ps with
  | nil => simp at n
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    rw [agg]
    rcases List.mem_cons.mp n with rfl|m
    · have z := (leAgg (F:=fun _ => 0) h.2).1; rw [aggZero] at z;omega
    have := ih m h.2;have := h.1;omega

theorem gridPerm (g : EqualGrid s p ps) (f : ps.Perm ds) : EqualGrid s p ds := by
  refine ⟨g.side,f.length_eq.symm.trans g.count,fun q h => g.ok q (f.mem_iff.mpr h),
    fun q h => g.areas q (f.mem_iff.mpr h),?_⟩
  intro c
  have u {l r : List Box} (a : l.Perm r) : mass c r=mass c l := by
    induction a with
    | nil => rfl
    | cons a _ ih => simp only [mass,ih]
    | swap => simp only [mass];omega
    | trans _ _ ih jh => exact jh.trans ih
  exact (u f).trans (g.cover c)

variable (H : Setup p m s k t ps)
include H
theorem ok (n : q∈ps) : q.ok := H.grid.ok _ (List.mem_cons_of_mem _ n)
theorem bounds (n : q∈ps) :
    -s≤q.a ∧ q.b≤s ∧ -s≤q.c ∧ q.d≤s ∧ -s≤q.e ∧ q.f≤s :=
  Two20.limits H.grid (List.mem_cons_of_mem _ n)
theorem area (n : q∈ps) : (p:Int)*q.area=6*s^2 := H.grid.areas _ (List.mem_cons_of_mem _ n)

theorem netLoss : agg loss ps=k := by
  have a := (moments H.grid.side H.grid.ok H.grid.cover 0).2
  have e (l : List Box) : agg lengthDiff l= -agg loss l := by
    induction l with
    | nil => rfl
    | cons q l ih => rw [agg,agg,diff,ih];omega
  rw [tiles,agg,e,diff] at a
  simp only [loss,cap,bot,tip] at a;omega

theorem nonneg (n : q∈ps) : 0≤loss q := by
  rcases H.sign _ n with h|h
  · exact Int.le_of_eq (parZero (ok H n) h).symm
  omega

theorem maxLoss (n : q∈ps) : loss q≤k :=
  by rw [←netLoss H];exact oneLoss n (fun _ h => nonneg H h)

end Border19
