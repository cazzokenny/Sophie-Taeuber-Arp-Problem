import Plus.RectStrips
open Contact Poly Peel
namespace Rect.Census
set_option maxHeartbeats 1200000
variable {u v s t : Rat} {q n : Nat} {ts xs : List Box}
/-- Unit square with the fixed trapezoid and pentagon removed. Their
union is a corner less the open unit J. -/
def gap (u s t : Rat) : Box := ⟨s,u,0,t⟩
structure Fixed (u v s t : Rat) (ts : List Box) : Prop where
  low : 0<s ∧ s<u ∧ u<1
  high : 0<t ∧ t<v ∧ v<1
  size : ts.length=137
  ratio : (139:Rat)*u*v=3
  unit : (139:Rat)*(u-s)*t=1
  good : valid ts
  units : equal 139 ts
  region : ∀ f g, total ts (weight f g)=
    (f 1-f 0)*(g 1-g 0)-(f u-f 0)*(g v-g 0)+(f u-f s)*(g t-g 0)

theorem jump (p : IsPrime q) (h : valid ts) (k : 0<n)
    (f : let E := total ts (cost (window q 0 1 0))
         E-count q 0 1 ts=(n:Rat) ∨ (count q 0 1 ts:Rat)-E=n) : q∣n := by
  obtain ⟨w,nz,_,b,g⟩ := crossPay p h (by decide : (1:Rat)≠0) k f
  have r : ¬small q w 1 := fun l => Nat.not_lt.mpr (mono _ _ l nz) b
  have d := strictRatio p r (by decide) nz
  rw [Rat.div_def] at d
  have z : small q n (q:Rat) := by
    apply O.change (O.mul g d)
    rw [show (1:Rat)⁻¹=1 by decide +kernel]
    calc
      _ = (n:Rat)*(q:Rat)⁻¹*(w*w⁻¹) := by grind
      _ = _ := by rw [Rat.mul_inv_cancel _ nz];grind
  simpa using payPower (x:=n) (n:=1) p (by simpa using z)

theorem located (p : IsPrime q) (h : valid ts) (u : ts.length<q) (v : n<q)
    (g : total ts (cost (window q 0 1 0))=n) : count q 0 1 ts=n := by
  have d := countBound q 0 1 ts
  by_cases a : count q 0 1 ts<n
  · have z : 0<n-count q 0 1 ts := by omega
    have k := jump p h z (by
      left;rw [g]
      have l := congrArg (fun r : Nat => (r:Rat))
        (show n-count q 0 1 ts+count q 0 1 ts=n by omega)
      dsimp only at l;rw [Rat.natCast_add] at l;grind)
    have := Nat.le_of_dvd z k;omega
  by_cases b : n<count q 0 1 ts
  · have z : 0<count q 0 1 ts-n := by omega
    have k := jump p h z (by
      right;rw [g]
      have l := congrArg (fun r : Nat => (r:Rat))
        (show count q 0 1 ts-n+n=count q 0 1 ts by omega)
      dsimp only at l;rw [Rat.natCast_add] at l;grind)
    have := Nat.le_of_dvd z k;omega
  omega

theorem regular (x : Rat) : inside q 0 1 x ↔ O q x := by
  rw [membership];unfold small
  rw [show (1:Rat)⁻¹=1 by decide +kernel,Rat.mul_one]

theorem Fixed.cnt (a : Fixed u v s t ts) (p : IsPrime q) (b : 137<q) (h : O q v)
    (l : ¬O q t) : tally ts (across q 1)=136 := by
  rw [proj]
  apply located p (flipValid a.good) (by rw [List.length_map,a.size];exact b) (by omega)
  let g := window q 0 1 0
  have r : total (ts.map Box.flip) (weight g id)=total ts (weight id g) := by
    simp only [total,List.map_map];apply congrArg List.sum
    apply List.map_congr_left;intro e _
    simp only [Function.comp_apply,Box.flip,weight];grind
  rw [byArea (flipValid a.good) (flipEqual a.units),r,a.region]
  have h1 : g 1=1 := by unfold g window;rw [if_pos ((regular 1).mpr (one _))];grind
  have h0 : g 0=0 := by unfold g window;rw [if_pos (inside.center _ _ _)];grind
  have hv : g v=v := by unfold g window;rw [if_pos ((regular _).mpr h)];grind
  have ht : g t=0 := by unfold g window;rw [if_neg (mt (regular _).mp l)]
  rw [h1,h0,hv,ht];dsimp only [id];rw [Rat.natCast_ofNat,Rat.natCast_ofNat]
  have := a.ratio;grind

theorem Fixed.force (a : Fixed u v s t ts) (p : IsPrime q) (b : 137<q) (h : O q v)
    (l : ¬O q t) : ∃ xs, ts.Perm (gap u s t::xs) ∧ Notch 139 3 u v xs := by
  have j := a.cnt p b h l
  obtain ⟨e,ys,m,_,k⟩ := uniqueOut (show tally ts (across q 1)+1=ts.length by rw [j,a.size])
  have g := a.good e (m.mem_iff.mpr (by simp))
  have n := a.units e (m.mem_iff.mpr (by simp))
  have c : ∀ f : Rat → Rat, (f e.r-f e.l)*(spike t e.t-spike t e.b)=f u-f s := by
    intro f
    have r := a.region f (spike t)
    have w : ¬small q t 1 := fun m => l ((regular _).mp ((membership _ _ _).mpr m))
    rw [edgeY q 1 t w m k] at r
    have d := a.high
    rw [show spike t 1=0 by unfold spike;grind,show spike t 0=0 by unfold spike;grind,
      show spike t v=0 by unfold spike;grind,show spike t t=1 by simp [spike]] at r
    exact r.trans (by grind)
  have i := moment a.low.2.1 g.2.1 c
  have et : e.t=t := by unfold spike at i;grind
  obtain ⟨_,el,er⟩ := i
  simp only [Box.w,Box.h,Rat.natCast_ofNat,er,el,et] at n
  have ar := a.unit
  have eb : e.b=0 := by
    have z := a.low
    have k : 0<139*(u-s) := by grind
    apply canc k;grind
  have E : e=gap u s t := by cases e;unfold gap;congr <;> assumption
  subst e
  refine ⟨ys,m,by decide,by decide,?_,?_,?_,?_,?_,?_,?_⟩
  · have n := m.length_eq;rw [List.length_cons,a.size] at n;omega
  · have := a.low;grind
  · have := a.high;grind
  · simpa using a.ratio
  · exact fun d hd => a.good d (m.mem_iff.mpr (by simp [hd]))
  · exact fun d hd => a.units d (m.mem_iff.mpr (by simp [hd]))
  · intro x y;unfold mass
    have r := a.region (step x) (step y)
    rw [perm m,cons] at r
    rw [cons]
    simp only [gap,corner,weight] at r ⊢;grind
#print axioms Fixed.force
end Rect.Census
