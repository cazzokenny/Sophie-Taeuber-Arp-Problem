import Plus.SmallY
open Poly Peel Junction
namespace Few
set_option maxHeartbeats 1700000
variable {s x y : Int} {k : Nat} {a b c : Box}

theorem canonical (f : k≤9) (p : 0<k) (hx : 0≤x) (hy : 0≤y) (z : x+y<s)
    (h : valid s k a b c) (e : sectors s x y a b c) : HasArms s k a b c := by
  obtain ⟨an,ae,aw,_⟩ := rays hx hy z
  have a1 : a=north s x y := by
    apply ext h.1.1 an
    intro t
    rw [(e t).1];have := t.low;have := t.high
    simp only [Box.has,hex,north];omega
  have b1 : b=east s x y := by
    apply ext h.2.1.1 ae
    intro t
    rw [(e t).2.1];have := t.low;have := t.high
    simp only [Box.has,hex,east];omega
  have c1 : c=west s x y := by
    apply ext h.2.2.1 aw
    intro t
    rw [(e t).2.2];have := t.low;have := t.high
    simp only [Box.has,hex,west];omega
  subst a b c
  obtain ⟨i,u⟩ := h.1.2
  obtain ⟨j,w⟩ := h.2.2.2
  obtain ⟨rfl,l,m,n,cg,t⟩ := Few.fullY f p hx hy z u w
  exact ⟨i,s-x,l,m,by omega,n,.inl ⟨t.trans cg.symm,t⟩⟩

theorem orient (f : k≤9) (p : 0<k) (h : inside s x y) : forced s x y k := by
  unfold inside at h
  have canon (u v : Int) (a : 0≤u) (b : 0≤v) (c : u+v<s) : forced s u v k :=
    fun _ _ _ => Few.canonical f p a b c
  by_cases a : 0≤x
  · by_cases b : 0≤y
    · exact canon _ _ a b (by omega)
    by_cases g : 0≤x+y
    · exact reflectRule (canon _ _ g (by omega) (by omega))
    exact cycleRule (cycleRule (canon _ _ (by omega) (by omega) (by omega)))
  by_cases b : 0≤y
  · by_cases g : 0≤x+y
    · exact cycleRule (reflectRule (canon _ _ (by omega) (by omega) (by omega)))
    exact cycleRule (canon _ _ b (by omega) (by omega))
  exact cycleRule (cycleRule (reflectRule (canon _ _ (by omega) (by omega) (by omega))))

theorem arbitraryY (f : k≤9) (p : 0<k) (h : inside s x y)
    (v : valid s k a b c) (e : sectors s x y a b c ∨ inverted s x y a b c) : HasArms s k a b c := by
  rcases e with u|u
  · exact Few.orient f p h a b c v u
  have swap (p : Box) (w : equal s k p) : equal s k (mirror p) :=
    shift w (.mirror p) (Edge.preserve 1 p w.1)
  have l : sectors s y x (mirror c) (mirror b) (mirror a) := by
    intro t
    have l := u (Edge.change 1 t)
    simp only [Box.has,hex,mirror,Edge.change] at l ⊢;grind
  obtain ⟨n,w,lo,m,pos,j,z⟩ := Few.orient f p (x:=y) (y:=x) (s:=s) (by unfold inside at *;omega)
    _ _ _ ⟨swap c v.2.2,swap b v.2.1,swap a v.1⟩ l
  refine ⟨n,w,lo,m,pos,j,?_⟩
  rcases z with ⟨g,q⟩|⟨g,q⟩|⟨g,q⟩
  · exact .inr (.inl ⟨q.trans (.symm (.mirror _)),g.trans (.symm (.mirror _))⟩)
  · exact .inl ⟨q.trans (.symm (.mirror _)),g.trans (.symm (.mirror _))⟩
  · exact .inr (.inr ⟨q.trans (.symm (.mirror _)),g.trans (.symm (.mirror _))⟩)

theorem centralLine (d : Axis) {s t : Int} {k : Nat} {a : Box} (p : 0<k) (f : k<24)
    (lo : 0≤t) (hi : t<s) (ha : equal s k a)
    (e : ∀ q, a.has q ↔ (hex s).has q ∧ t≤test d q) : t=0 ∧ 2∣k := by
  have ok : (facing d (cap s (s-t))).ok := by
    cases d <;> simp only [facing,turns,turn,cap,Box.ok] <;> omega
  have l : a=facing d (cap s (s-t)) := by
    apply ext ha.1 ok
    intro q;rw [e]
    have := q.low;have := q.high
    cases d <;> simp only [facing,turns,turn,cap,test,Box.has,hex] <;> omega
  obtain ⟨_,i,h⟩ := ha
  unfold weight at h
  rw [l,←(congruent d _).sameArea] at h
  have := Few.chord (s:=s) (i:=i) (r:=s-t) p f (by omega) (by omega) h
  have e : t=0 := by omega
  subst t
  rw [Int.sub_zero] at h
  unfold cap Box.area at h;dsimp only at h
  have t1 := Int.mul_pos hi hi
  have E : (k:Int)=2*i := Int.eq_of_mul_eq_mul_left (show 3*s^2≠0 by grind) (by grind)
  exact ⟨rfl,by omega⟩
#print axioms Few.centralLine
#print axioms Few.arbitraryY
end Few
