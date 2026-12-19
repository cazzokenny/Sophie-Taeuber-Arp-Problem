import Plus.RayCount
open Poly
namespace HalfNet
set_option maxHeartbeats 3200000

variable {ps : List Box} {v w u : V} {s : Int} {wide : Bool} {p q r : Box}
def middle (v w u : V) :=
  (v.x=w.x ∧ w.x=u.x ∧ (v.y<w.y ∧ w.y<u.y ∨ u.y<w.y ∧ w.y<v.y)) ∨
  ((v.y=w.y ∧ w.y=u.y ∨ v.z=w.z ∧ w.z=u.z) ∧ (v.x<w.x ∧ w.x<u.x ∨ u.x<w.x ∧ w.x<v.x))
theorem pinch (t : middle v w u) (x : touch p v) (y : touch p u)
    (i : touch q v) (j : touch q u) (k : p.ok) (e : q.ok) (f : touch r w) (g : r.ok) (h : split p q)
    (a : split p r) (c : split q r) : False := by
  simp only [touch,Box.ok,V.z,middle,split] at *
  omega

theorem lone (b : Mesh s wide ps) (a : joint ps v) (c : joint ps w)
    (d : joint ps u) : ¬middle v w u := by
  intro h
  obtain ⟨p,m,i,j,k⟩ := common b a c d
  obtain ⟨q,f,h1,l,g⟩ := another b a d p
  obtain ⟨r,t,h2,h3,x⟩ := third c p q
  exact pinch h i k l g (b.ok _ m) (b.ok _ f) x (b.ok _ t) (b.sep _ m _ f h1)
    (b.sep _ m _ t h2) (b.sep _ f _ t h3)

def tri (p : Box) := (p.e=p.a+p.c ∧ p.f=p.b+p.c ∧ p.f=p.a+p.d) ∨
  (p.f=p.b+p.d ∧ p.e=p.b+p.c ∧ p.e=p.a+p.d)

theorem notTri (b : Mesh s wide ps) (sz : ps.length=4) (m : p∈ps) : ¬tri p := by
  intro e
  apply b.nonsquare sz _ m (p.b-p.a)
  unfold Box.area
  rcases e with ⟨f,g,h⟩|⟨f,g,h⟩ <;> grind

theorem diff (a : v≠w) : v.x≠w.x ∨ v.y≠w.y := by
  cases v;cases w;simp only [ne_eq,V.mk.injEq] at *;omega
theorem tip (l : touch p v) (r : touch p w) (h : touch p u) (g : p.ok)
    (x : v.x=w.x ∧ (v.x=p.a ∨ v.x=p.b))
    (y : v.y=u.y ∧ (v.y=p.c ∨ v.y=p.d))
    (z : w.z=u.z ∧ (w.z=p.e ∨ w.z=p.f)) (a : v≠w) : tri p := by
  have := diff a
  simp only [touch,V.z,Box.ok] at *
  rcases x with ⟨hx,e|e⟩ <;> rcases y with ⟨hy,f|f⟩ <;> rcases z with ⟨hz,t|t⟩
  all_goals first | (left;omega) | (right;omega) | omega

theorem orderThree (x y z : Int) (a : x≠y) (b : x≠z) (c : y≠z) :
    (x<y ∧ y<z ∨ z<y ∧ y<x) ∨ (x<z ∧ z<y ∨ y<z ∧ z<x) ∨ (y<x ∧ x<z ∨ z<x ∧ x<y) := by omega

theorem triangle (a : v≠w) (b : v≠u) (c : w≠u)
    (l : touch p v) (r : touch p w) (h : touch p u) (g : p.ok)
    (x : shared p v w) (y : shared p v u) (z : shared p w u)
    (k : ¬middle v w u) (m : ¬middle v u w) (n : ¬middle w v u) : tri p := by
  have h1 : ¬(v.x=w.x ∧ w.x=u.x) := by
    intro d
    have da := diff a;have db := diff b;have dc := diff c
    rcases orderThree v.y w.y u.y (by omega) (by omega) (by omega) with t|t|t
    · exact k (.inl ⟨by omega,by omega,t⟩)
    · exact m (.inl ⟨by omega,by omega,t⟩)
    · exact n (.inl ⟨by omega,by omega,t⟩)
  have h2 : ¬(v.y=w.y ∧ w.y=u.y) := by
    intro d
    have da := diff a;have db := diff b;have dc := diff c
    rcases orderThree v.x w.x u.x (by omega) (by omega) (by omega) with t|t|t
    · exact k (.inr ⟨.inl ⟨by omega,by omega⟩,t⟩)
    · exact m (.inr ⟨.inl ⟨by omega,by omega⟩,t⟩)
    · exact n (.inr ⟨.inl ⟨by omega,by omega⟩,t⟩)
  have h3 : ¬(v.z=w.z ∧ w.z=u.z) := by
    intro d
    have da := diff a;have db := diff b;have dc := diff c
    have gx : v.x≠w.x ∧ v.x≠u.x ∧ w.x≠u.x := by simp only [V.z] at d;omega
    rcases orderThree v.x w.x u.x (by omega) (by omega) (by omega) with t|t|t
    · exact k (.inr ⟨.inr ⟨by omega,by omega⟩,t⟩)
    · exact m (.inr ⟨.inr ⟨by omega,by omega⟩,t⟩)
    · exact n (.inr ⟨.inr ⟨by omega,by omega⟩,t⟩)
  clear k m n
  rcases x with x|x|x <;> rcases y with y|y|y <;> rcases z with z|z|z
  · have a1 := x.1;have a2 := y.1;exact False.elim (h1 ⟨by grind,by grind⟩)
  · have a1 := x.1;have a2 := y.1;exact False.elim (h1 ⟨by grind,by grind⟩)
  · have a1 := x.1;have a2 := y.1;exact False.elim (h1 ⟨by grind,by grind⟩)
  · have a1 := x.1;have a2 := z.1;exact False.elim (h1 ⟨by grind,by grind⟩)
  · have a1 := y.1;have a2 := z.1;exact False.elim (h2 ⟨by grind,by grind⟩)
  · exact tip l r h g (by grind) (by grind) (by grind) (by grind)
  · have a1 := x.1;have a2 := z.1;exact False.elim (h1 ⟨by grind,by grind⟩)
  · exact tip r l h g (by grind) (by grind) (by grind) (by grind)
  · have a1 := y.1;have a2 := z.1;exact False.elim (h3 ⟨by grind,by grind⟩)
  · have a1 := y.1;have a2 := z.1;exact False.elim (h1 ⟨by grind,by grind⟩)
  · have a1 := x.1;have a2 := z.1;exact False.elim (h2 ⟨by grind,by grind⟩)
  · exact tip l h r g (by grind) (by grind) (by grind) (by grind)
  · have a1 := x.1;have a2 := y.1;exact False.elim (h2 ⟨by grind,by grind⟩)
  · have a1 := x.1;have a2 := y.1;exact False.elim (h2 ⟨by grind,by grind⟩)
  · have a1 := x.1;have a2 := y.1;exact False.elim (h2 ⟨by grind,by grind⟩)
  · exact tip r h l g (by grind) (by grind) (by grind) (by grind)
  · have a1 := x.1;have a2 := z.1;exact False.elim (h2 ⟨by grind,by grind⟩)
  · have a1 := y.1;have a2 := z.1;exact False.elim (h3 ⟨by grind,by grind⟩)
  · have a1 := y.1;have a2 := z.1;exact False.elim (h1 ⟨by grind,by grind⟩)
  · exact tip h l r g (by grind) (by grind) (by grind) (by grind)
  · have a1 := x.1;have a2 := z.1;exact False.elim (h3 ⟨by grind,by grind⟩)
  · exact tip h r l g (by grind) (by grind) (by grind) (by grind)
  · have a1 := y.1;have a2 := z.1;exact False.elim (h2 ⟨by grind,by grind⟩)
  · have a1 := x.1;have a2 := z.1;exact False.elim (h3 ⟨by grind,by grind⟩)
  · have a1 := x.1;have a2 := y.1;exact False.elim (h3 ⟨by grind,by grind⟩)
  · have a1 := x.1;have a2 := y.1;exact False.elim (h3 ⟨by grind,by grind⟩)
  · have a1 := x.1;have a2 := y.1;exact False.elim (h3 ⟨by grind,by grind⟩)

theorem different (g : p.ok) (a : q.ok) (b : r.ok)
    (h : split p q) (i : split p r) (j : split q r)
    (x : touch p v) (y : touch q v) (z : touch r v)
    (l : touch p w) (m : touch q w) (n : touch r w)
    (d : v≠w) : False := by
  have := diff d
  simp only [touch,Box.ok,split,V.z] at *;omega

theorem sizeFour (b : Mesh s wide ps) (a : joint ps v) (c : joint ps w) (n : v≠w) :
    ps.length=4 := by
  obtain ⟨p,q,r,⟨i,x⟩,⟨j,y⟩,⟨k,z⟩,e,f,g⟩ := a
  by_cases h : ps.length=4
  · exact h
  have all (u : Box) (t : u∈ps) : touch u w := by
    by_cases d : touch u w
    · exact d
    obtain ⟨a1,a2,a3,⟨m1,y1⟩,⟨m2,y2⟩,⟨m3,y3⟩,d1,d2,d3⟩ := c
    have e1 := List.length_erase_of_mem t
    have s1 : a1 ∈ ps.erase u := (List.mem_erase_of_ne (by grind : a1≠u)).mpr m1
    have e2 := List.length_erase_of_mem s1
    have s2 : a2 ∈ (ps.erase u).erase a1 := by
      rw [List.mem_erase_of_ne d1.symm,List.mem_erase_of_ne (by grind : a2≠u)];exact m2
    have e3 := List.length_erase_of_mem s2
    have s3 : a3 ∈ ((ps.erase u).erase a1).erase a2 := by
      rw [List.mem_erase_of_ne d3.symm,List.mem_erase_of_ne d2.symm,
        List.mem_erase_of_ne (by grind : a3≠u)];exact m3
    have := List.length_pos_of_mem s3
    have := b.size;omega
  exact False.elim (different (b.ok _ i) (b.ok _ j) (b.ok _ k)
    (b.sep _ i _ j e) (b.sep _ i _ k f) (b.sep _ j _ k g) x y z (all _ i) (all _ j) (all _ k) n)

theorem atMostTwo (b : Mesh s wide ps) (a : joint ps v) (c : joint ps w)
    (d : joint ps u) (n : v≠w) (k : v≠u) : w=u := by
  by_cases y : w=u
  · exact y
  obtain ⟨p,m,h,t,r⟩ := common b a c d
  exact False.elim (notTri b (sizeFour b a c n) m (triangle n k y h t r (b.ok _ m) (edge b a c m h t)
    (edge b a d m h r) (edge b c d m t r) (lone b a c d) (lone b a d c) (lone b c a d)))
#print axioms atMostTwo
end HalfNet
