import Plus.RectSeparate
open Contact Poly Peel
namespace Rect.Slope
set_option maxHeartbeats 950000
variable {xs : List Box} {u v : Rat} {e : Box}
def fills (xs : List Box) (u v : Rat) :=
  ∀ x, 0≤x → x<1 → ∀ f, total xs (edge x f)=f v-f u
theorem zeroSide (h : proper xs) (x : Rat) (l : ¬(0≤x ∧ x<1)) (f : Rat → Rat) :
    total xs (edge x f)=0 := by
  apply sumZero;intro e he;have := h _ he;unfold edge;grind

theorem measured (h : proper xs) (f : fills xs u v) (g w : Rat → Rat) :
    total xs (weight g w)=(g 1-g 0)*(w v-w u) := by
  let L := fun j => total xs (weight j w)-(j 1-j 0)*(w v-w u)
  have lin (a b : Rat → Rat) (k : Rat) :
      L (fun x => a x-k*b x)=L a-k*L b := by
    have r := addL xs w a b k
    unfold mass at r;unfold L;grind
  have bd (a : Rat → Rat) (j : ∀ x∈coords xs, a x=0) : L a=0 := by
    have r := (support xs a w j).1
    have a0 := j 0 (by simp [coords]);have a1 := j 1 (by simp [coords])
    unfold mass at r;unfold L;rw [a0,a1] at r ⊢;grind
  have cut (x : Rat) : L (step x)=0 := by
    have z : total xs (weight (step x) w)=0-total xs (edge x w) := by
      have l : total xs (fun _ => 0)=0 := sumZero _ _ (fun _ _ => rfl)
      rw [←l,←minus];apply sumEq;intro e he
      have := h _ he;unfold weight step edge;grind
    unfold L;rw [z]
    by_cases b : 0≤x ∧ x<1
    · rw [f x b.1 b.2];unfold step;grind
    · rw [zeroSide h _ b];unfold step;grind
  have r := arbitrary _ _ lin bd cut g;unfold L at r;grind

theorem dimensions (h : proper xs) (f : fills xs u v) : v-u=xs.length := by
  have r := measured h f id id
  have t (ys : List Box) (l : proper ys) : total ys (weight id id)=ys.length := by
    induction ys with
    | nil => simp [nil]
    | cons e es ih =>
      have w : weight id id e=1 := (l e (by simp)).2.2.2.2
      rw [cons,w,ih (fun a y => l a (by simp [y])),List.length_cons,Rat.natCast_add]
      rw [show ((1:Nat):Rat)=1 by decide];grind
  rw [t xs h] at r;dsimp only [id] at r;grind

theorem memberLevel (h : proper xs) (f : fills xs u v) (he : e∈xs)
    (a : Rat) (l : e.b≤a) (b : a<e.t) : u≤a ∧ a<v := by
  have t := h _ he
  have p := f e.l t.1 (by grind) (step a)
  have nonneg (d : Box) (hd : d∈xs) : 0≤ -edge e.l (step a) d := by
    have := h _ hd;unfold edge step;grind
  have r := massZero xs (fun d => -edge e.l (step a) d) nonneg
  have m : total xs (fun d => -edge e.l (step a) d)= -total xs (edge e.l (step a)) := by
    rw [sumEq _ _ (fun d => (-1)*edge e.l (step a) d) (by intro d _;grind),times];grind
  have s : edge e.l (step a) e= -1 := by unfold edge step;grind
  have k : total xs (fun d => -edge e.l (step a) d)≠0 := by
    intro z;have j := r.2 z e he;dsimp only at j;rw [s] at j;grind
  rw [m,p] at r k
  have pos := r.1
  unfold step at pos k;grind

theorem contains (h : proper xs) (f : fills xs u v) (he : e∈xs) : u≤e.b ∧ e.t≤v := by
  have hb := (h _ he).2.2.2.1
  have a := memberLevel h f he e.b (by grind) hb
  refine ⟨a.1,?_⟩
  by_cases s : v<e.t
  · have := memberLevel h f he v (by grind) s;grind
  · grind

def scale (u : Rat) (m : Nat) (e : Box) : Box :=
  ⟨e.l,e.r,(e.b-u)/m,(e.t-u)/m⟩
theorem scaleH {n : Nat} (u : Rat) (l : 0<n) (e : Box) : n*(scale u n e).h=e.h := by
  have b := natnz l
  simp only [Box.h,scale]
  have := Rat.div_mul_cancel (a:=e.b-u) b
  have := Rat.div_mul_cancel (a:=e.t-u) b;grind

theorem squeezed {a b : Rat} {n : Nat} (t : 0<n) (l : u≤a) (g : a<b)
    (r : b≤v) (eq : v-u=n) :
    0≤(a-u)/n ∧ (a-u)/n < (b-u)/n ∧ (b-u)/n ≤ 1 := by
  have p := Rat.natCast_pos.mpr t
  have j (x : Rat) : (x-u)/n*n=x-u := Rat.div_mul_cancel (by grind)
  have m : 0≤(n:Rat) := by grind
  have k := j a;have y := j b
  constructor
  · by_cases i : (a-u)/n<0
    · have := Rat.mul_lt_mul_of_pos_right i p;grind
    · grind
  constructor
  · by_cases i : (b-u)/n≤(a-u)/n
    · have := Rat.mul_le_mul_of_nonneg_right i m;grind
    · grind
  · by_cases i : 1<(b-u)/n
    · have := Rat.mul_lt_mul_of_pos_right i p;grind
    · grind

theorem normalize (h : proper xs) (f : fills xs u v) (pos : 0<xs.length) :
    Board xs.length (xs.map (scale u xs.length)) := by
  have len := dimensions h f
  refine ⟨pos,by rw [List.length_map],?_,?_,?_⟩
  · intro p hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    obtain ⟨y,z⟩ := contains h f hs
    obtain ⟨a,b,c,d,_⟩ := h _ hs
    exact ⟨a,b,c,squeezed pos y d z len⟩
  · intro p hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    have j := scaleH u pos s
    rw [Rat.mul_comm _ (scale u xs.length s).w,Rat.mul_assoc,j]
    exact (h _ hs).2.2.2.2
  · intro x y
    let g := fun r => step y ((r-u)/xs.length)
    have e : total (xs.map (scale u xs.length)) (weight (step x) (step y)) =
        total xs (weight (step x) g) := by simp only [total,List.map_map];rfl
    unfold mass;rw [e,measured h f]
    have a : g v=step y 1 := by
      unfold g;rw [len,Rat.div_def,Rat.mul_inv_cancel _ (natnz pos)]
    have b : g u=step y 0 := by
      unfold g;rw [Rat.div_def,show (u-u)*(xs.length:Rat)⁻¹=0 by grind]
    rw [a,b];grind
#print axioms normalize
end Rect.Slope
