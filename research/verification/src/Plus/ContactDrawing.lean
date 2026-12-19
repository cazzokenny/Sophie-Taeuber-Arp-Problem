import Plus.ContactPin
import Plus.RaySeparator
open Poly Few HalfNet Junction
namespace ContactOrder
open Normal
set_option maxHeartbeats 2400000
set_option maxRecDepth 4500

def prevN : Normal → Normal
  | x => ny | z => x | y => z | nx => y | nz => nx | ny => nz
def nextN : Normal → Normal
  | x => z | z => y | y => nx | nx => nz | nz => ny | ny => x

/-- With the normal d fixed, use the next normal as the parameter on
the common support line. The two intervals must overlap in positive length. -/
def contact (p q : Box) (d : Normal) :=
  level p d + level q (opp d) = 0 ∧
  max (level p d - level p (prevN d)) (-level q (opp (nextN d))) <
    min (level p (nextN d)) (level p d + level q (opp (prevN d)))
instance (p q : Box) (d : Normal) : Decidable (contact p q d) := by
  unfold contact;infer_instance

def atBox (rs : List Box) (i : Nat) := rs.getD i (hex 0)
theorem getBox {rs : List Box} {i : Nat} (h : i<rs.length) :
    atBox rs i=rs[i] := by
  simp only [atBox,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
theorem atMem {rs : List Box} {i : Nat} (h : i<rs.length) : atBox rs i∈rs := by
  rw [getBox h];exact List.getElem_mem h

/-- Only comparisons of ordered supports are required of the second drawing.
No equality of positions, lengths, contact points or scale is assumed. -/
def respects (rs ps : List Box) :=
  ∀ i, i<rs.length → ∀ j, j<rs.length → ∀ d,
    contact (atBox rs i) (atBox rs j) d →
      level (atBox ps i) d + level (atBox ps j) (opp d) ≤ 0

def sits (e : Seam) (D : Int) (rs : List Box) :=
  match e.mate with
  | none => level (atBox rs e.i) e.d=D
  | some j => contact (atBox rs e.i) (atBox rs j) e.d
instance (e : Seam) (D : Int) (rs : List Box) : Decidable (sits e D rs) := by
  unfold sits;cases e.mate <;> infer_instance

def normals := [x,z,y,nx,nz,ny]
theorem memNormals (d : Normal) : d∈normals := by cases d <;> decide

def Plan.valid (P : Plan) (n : Nat) (D : Int) (rs : List Box) :=
  decide (0<D ∧ rs.length=n) && P.pins n &&
    P.seams.all (fun e => decide (e.safe n ∧ sits e D rs)) &&
    (List.range n).all (fun i =>
      let r := atBox rs i
      decide (r.ok ∧ 0<r.area ∧ (n:Int)*r.area=6*D^2) &&
      normals.all (fun d => decide (account P.seams i d=len r d)))

structure Drawing (s : Int) (n : Nat) (ps : List Box) : Prop where
  pos : 0<s
  count : ps.length=n
  tiles : ∀ p∈ps, p.ok ∧ (n:Int)*p.area=6*s^2 ∧ ∀ d,level p d≤s

variable {ps rs xs : List Box} {D s : Int} {n : Nat} {P : Plan}

theorem inFrame {p : Box} (a : Part s n (hex s) ps) (m : p∈ps) :
    ∀ d,level p d≤s := by
  have z := coordinates (a.ok p m) (subset a m)
  intro d;cases d <;> simp only [level,hex] at * <;> omega

theorem placed (h : Dissection s n xs) (p : SameLayout xs ps) : Drawing s n ps := by
  obtain ⟨j,_,r⟩ := p
  have a : Action (fun q => oriented q j) := by
    by_cases z : j<6
    · simpa only [oriented,if_pos z] using turnsOK (j%6)
    simpa only [oriented,if_neg z] using act reflect (turnsOK (j%6))
  have t : oriented (hex s) j=hex s := by
    have b (k : Nat) : turns (hex s) k=hex s := by
      induction k with
      | zero => rfl
      | succ k ih => rw [turns,ih];simp [turn,hex]
    simp only [oriented,show mirror (hex s)=hex s by rfl,ite_self,b]
  have v := moved a (whole h)
  rw [t] at v
  refine ⟨h.side,by rw [←r.length_eq,List.length_map,h.count],?_⟩
  intro q m
  have f := r.mem_iff.mpr m
  have w := v.areas q f
  refine ⟨v.ok q f,?_,inFrame v f⟩
  simpa [weight] using w

def displacement (D s : Int) (rs ps : List Box) : Field6 :=
  fun i => delta D s (atBox rs i) (atBox ps i)

theorem gapSign (a : Drawing s n ps) (u : respects rs ps)
    (l : rs.length=n) (h : 0<D) (e : Seam) (v : e.safe n) (g : sits e D rs) :
    e.diff (displacement D s rs ps)≤0 := by
  have m := v.1
  unfold sits at g
  unfold Seam.diff
  cases w : e.mate with
  | none =>
    have k := (a.tiles _ (atMem (rs:=ps) (i:=e.i) (by rw [a.count];exact m))).2.2 e.d
    have y := Int.mul_le_mul_of_nonneg_right k (Int.le_of_lt h)
    simp only [w] at g ⊢
    simp only [displacement,delta,g];grind
  | some j =>
    have b : j<n := by simp only [Seam.safe,w] at v;exact v.2.2
    simp only [w] at g ⊢
    have t := u e.i (by omega) j (by omega) e.d g
    have y := Int.mul_le_mul_of_nonneg_right t (Int.le_of_lt h)
    have z := congrArg (fun k : Int => k*s) g.1
    simp only [displacement,delta] at *
    grind

theorem determine (a : Drawing s n ps) (v : P.valid n D rs=true) (u : respects rs ps) :
    ps.map (stretch D) = rs.map (stretch s) := by
  simp only [Plan.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at v
  obtain ⟨⟨⟨⟨hd,l⟩,p⟩,g⟩,h⟩ := v
  have b := pin (F:=displacement D s rs ps) p (fun e m => (g e m).1)
    (fun e m => gapSign a u l hd e (g e m).1 (g e m).2)
  have k : ∀ i∈List.range n,∀ d,displacement D s rs ps i d=0 := by
    apply b
    intro i m
    obtain ⟨⟨y,t,w⟩,z⟩ := h i m
    have r : account P.seams i=len (atBox rs i) := funext fun d => z d (memNormals d)
    have o := List.mem_range.mp m
    obtain ⟨q,f,_⟩ := a.tiles _ (atMem (rs:=ps) (i:=i) (by rw [a.count];exact o))
    rw [r]
    apply localBound a.pos hd y q t
    apply Int.eq_of_mul_eq_mul_left (show (n:Int)≠0 by omega)
    rw [Int.mul_left_comm _ (D^2),f,Int.mul_left_comm _ (s^2),w]
    grind
  apply List.ext_getElem (by simp [l,a.count])
  intro i j r
  rw [List.getElem_map,List.getElem_map,←getBox,←getBox]
  exact fromZero (k i (List.mem_range.mpr (by simp only [List.length_map,a.count] at j;exact j)))

end ContactOrder
