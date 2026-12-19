import Plus.StepTenY
open Poly Junction Peel Few HalfNet 
namespace Pan04
set_option maxHeartbeats 5000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

structure Case (s : Int) (m : Nat) (ps : List Box) : Prop where
  pos : 0<s
  lo : 2≤m
  hi : m=5
  part : Part s (2*m) (U s) ps
variable {x y : Int} {m i : Nat}

theorem Case.inside (g : Case s m ps) (p : Box) (i : p∈ps) : bounds s p := by
  have f := coordinates (g.part.ok p i) (subset g.part i)
  simp only [U,bounds] at f ⊢;omega
theorem Case.len (g : Case s m ps) : ps.length=m := by
  have a := measureOf g.part.weightOf
  simp only [HalfNet.measure,U,Box.area] at a
  have t := Int.mul_pos g.pos g.pos
  have : (ps.length:Int)=m := Int.eq_of_mul_eq_mul_left (show 3*s^2≠0 by grind) (by grind)
  omega
theorem Case.reg (g : Case s m ps) (o : r.ok)
    (a : ∀ t, r.has t → domain s t) (c : closed ps r) :
    ∃ qs, qs.Sublist ps ∧ Part s (2*m) r qs := by
  apply subregion g.part o _ c
  intro t l
  have := a t l;have := t.low;have := t.high;simp only [Box.has,U,domain] at *;omega
theorem Case.weight (g : Case s m ps) (o : r.ok)
    (a : ∀ t, r.has t → domain s t) (c : closed ps r) :
    ∃ i,0<i ∧ HalfNet.measure s m i r.area := by
  obtain ⟨l,_,h⟩ := g.reg o a c
  exact ⟨l.length,nonempty h,measureOf h.weightOf⟩

theorem Case.mirror (h : Case s m ps) : Case s m (ps.map (HalfNet.M s)) := by
  have l := moved (actionM s) h.part
  rw [show HalfNet.M s (U s)=U s by simp only [HalfNet.M,U,Box.mk.injEq];grind] at l
  exact ⟨h.pos,h.lo,h.hi,l⟩
theorem Case.noYbar (a : Case s m ps) (l : 0<y) (u : y<s) (c : cutY ps y) : False := by
  let r : Box := ⟨0,2*s-y,y,s,y,2*s⟩
  obtain ⟨i,_,e⟩ := a.weight (r:=r) (by simp only [Box.ok,r];omega)
    (by intro t h;simp only [Box.has,r,domain] at *;omega) (by
      intro p g t v b f h
      have w := a.inside _ g;have := c _ g
      have := v.low
      simp only [Box.has,r,bounds] at h w b f ⊢;omega)
  have E : (m:Int)*((2*s-y)^2-s^2)=3*i*s^2 := by
    simp only [HalfNet.measure,Box.area,r] at e;grind
  have k := castPos l
  have z := Rat.intCast_lt_intCast.mpr u
  have h := castPos a.pos
  let t := (2*(s:Rat)-y)/s
  have d : t*s=2*s-y := Rat.div_mul_cancel (by grind)
  apply halfBase a.lo (by have := a.hi;omega) t (Peel.small h (by grind)) (Peel.small h (by grind)) i
  have f := congrArg (fun j : Int => (j:Rat)) E
  simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_sub,Rat.intCast_pow,Rat.intCast_ofNat,←d] at f
  apply canc (Rat.mul_pos h h);grind

theorem Case.noCorner (a : Case s m ps) (l : s<x) (u : x<2*s) (c : cutX ps x) : False := by
  let r : Box := ⟨x,2*s,0,2*s-x,x,2*s⟩
  obtain ⟨i,_,e⟩ := a.weight (r:=r) (by simp only [Box.ok,r];omega)
    (by intro t h;simp only [Box.has,r,domain] at *;omega) (by
      intro p g t v b f h
      have w := a.inside _ g;have := c _ g
      have := v.low
      simp only [Box.has,r,bounds] at h w b f ⊢;omega)
  have E : (m:Int)*(2*s-x)^2=3*i*s^2 := by
    simp only [HalfNet.measure,Box.area,r] at e;grind
  have k := Rat.intCast_lt_intCast.mpr l
  have z := Rat.intCast_lt_intCast.mpr u
  rw [Rat.intCast_mul,Rat.intCast_ofNat] at z
  have h := castPos a.pos
  let t := (2*(s:Rat)-x)/s
  have d : t*s=2*s-x := Rat.div_mul_cancel (by grind)
  apply halfTip a.lo (by have := a.hi;omega) t (Peel.small h (by grind)) (Peel.small h (by grind)) i
  have f := congrArg (fun j : Int => (j:Rat)) E
  simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_sub,Rat.intCast_pow,Rat.intCast_ofNat,←d] at f
  apply canc (Rat.mul_pos h h);grind

theorem Case.barX (a : Case s m ps) (l : 0<x) (u : x<2*s) (c : cutX ps x) :
    required s m ps := by
  by_cases j : s<x
  · exact False.elim (a.noCorner j u c)
  obtain ⟨qs,h,g⟩ := a.reg (r:=tile x s 0) (by simp only [Box.ok,tile];omega)
    (by intro t k;simp only [Box.has,tile,domain] at *;omega) (by
      intro p y t v b f k
      have w := a.inside _ y;have := c _ y;have := v.low;have := v.high
      simp only [Box.has,tile,bounds] at k w b f ⊢;omega)
  have i := g.noTwo (by simp only [Central,tile];omega) a.pos (by have := a.lo;omega)
  have t := nonempty g
  have k := measureOf g.weightOf
  simp only [HalfNet.measure,tile,Box.area] at k
  have eq : 2*(m:Int)*x=3*qs.length*s := Int.eq_of_mul_eq_mul_right
    (show s≠0 by omega) (by grind)
  have b := Int.mul_le_mul_of_nonneg_left (show x≤s by omega) (show 0≤2*(m:Int) by omega)
  have z : 3*(qs.length:Int)≤2*m := Int.le_of_mul_le_mul_right (a:=s) (by grind) a.pos
  have HalfNet.M := a.hi
  subst m
  have g3 : qs.length≠3 := by
    intro r
    rw [r] at eq
    exact Ten04.absent a.pos (w:=x) (by norm_cast at eq) (.refl _) ⟨qs,g,r⟩
  have f : qs.length=1 := by omega
  rw [f] at eq
  have mem : tile x s 0 ∈ qs := by rw [g.single f];simp
  exact ⟨x,by simpa using eq,_,h.subset mem,.refl _⟩

theorem Case.barZ (a : Case s m ps) (l : 0<x) (u : x<2*s) (c : cutZ ps x) :
    required s m ps := by
  obtain ⟨w,g,p,v,j⟩ := a.mirror.barX (x:=2*s-x) (by omega) (by omega) (by
    intro q h
    obtain ⟨r,f,rfl⟩ := List.mem_map.mp h
    have := c r f;simp only [HalfNet.M];omega)
  exact ⟨w,g,liftM v j⟩
theorem Case.chord (a : Case s m ps) (c : chord s ps) : required s m ps := by
  rcases c with ⟨_,l,u,g⟩|⟨_,l,u,g⟩|⟨_,l,u,g⟩
  · exact a.barX l u g
  · exact False.elim (a.noYbar l u g)
  exact a.barZ l u g

end Pan04
