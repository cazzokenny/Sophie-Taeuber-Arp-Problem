import Plus.RayReflect
open Poly Junction Peel Few
namespace HalfNet
set_option maxHeartbeats 2400000
variable {s x y : Int} {m i : Nat} {ps : List Box}

def required (s : Int) (m : Nat) (ps : List Box) :=
  ∃ w : Int, 2*m*w=3*s ∧ ∃ p∈ps,Cong p (tile w s 0)

theorem Half.noYbar (a : Half s m ps) (l : 0<y) (u : y<s) (c : cutY ps y) : False := by
  let r : Box := ⟨0,2*s-y,y,s,y,2*s⟩
  obtain ⟨i,_,e⟩ := a.weight (r:=r) (by simp only [Box.ok,r];omega)
    (by intro t h;simp only [Box.has,r,domain] at *;omega) (by
      intro p g t v b f h
      have w := a.board.inside _ g;have := c _ g
      have := v.low
      simp only [Box.has,r,withinWin,bounds] at h w b f ⊢;omega)
  have E : (m:Int)*((2*s-y)^2-s^2)=3*i*s^2 := by
    simp only [measure,Box.area,r] at e;grind
  have k := castPos l
  have z := Rat.intCast_lt_intCast.mpr u
  have h := castPos a.pos
  let t := (2*(s:Rat)-y)/s
  have d : t*s=2*s-y := Rat.div_mul_cancel (by grind)
  apply halfBase a.lo (by have := a.hi;omega) t (Peel.small h (by grind)) (Peel.small h (by grind)) i
  have f := congrArg (fun j : Int => (j:Rat)) E
  simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_sub,Rat.intCast_pow,Rat.intCast_ofNat,←d] at f
  apply canc (Rat.mul_pos h h);grind

theorem Half.noCorner (a : Half s m ps) (l : s<x) (u : x<2*s) (c : cutX ps x) : False := by
  let r : Box := ⟨x,2*s,0,2*s-x,x,2*s⟩
  obtain ⟨i,_,e⟩ := a.weight (r:=r) (by simp only [Box.ok,r];omega)
    (by intro t h;simp only [Box.has,r,domain] at *;omega) (by
      intro p g t v b f h
      have w := a.board.inside _ g;have := c _ g
      have := v.low
      simp only [Box.has,r,withinWin,bounds] at h w b f ⊢;omega)
  have E : (m:Int)*(2*s-x)^2=3*i*s^2 := by
    simp only [measure,Box.area,r] at e;grind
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

theorem Half.barX (a : Half s m ps) (l : 0<x) (u : x<2*s) (c : cutX ps x) :
    required s m ps := by
  by_cases j : s<x
  · exact False.elim (a.noCorner j u c)
  obtain ⟨qs,h,g⟩ := a.reg (r:=tile x s 0) (by simp only [Box.ok,tile];omega)
    (by intro t k;simp only [Box.has,tile,domain] at *;omega) (by
      intro p y t v b f k
      have w := a.board.inside _ y;have := c _ y;have := v.low;have := v.high
      simp only [Box.has,tile,withinWin,bounds] at k w b f ⊢;omega)
  have i := g.noTwo (by simp only [Central,tile];omega) a.pos (by have := a.lo;omega)
  have t := nonempty g
  have k := measureOf g.weightOf
  simp only [measure,tile,Box.area] at k
  have eq : 2*(m:Int)*x=3*qs.length*s := Int.eq_of_mul_eq_mul_right
    (show s≠0 by omega) (by grind)
  have b := Int.mul_le_mul_of_nonneg_left (show x≤s by omega) (show 0≤2*(m:Int) by omega)
  have z : 3*(qs.length:Int)≤2*m := Int.le_of_mul_le_mul_right (a:=s) (by grind) a.pos
  have f : qs.length=1 := by have := a.hi;omega
  rw [f] at eq
  have mem : tile x s 0 ∈ qs := by rw [g.single f];simp
  exact ⟨x,by simpa using eq,_,h.subset mem,.refl _⟩

theorem Half.barZ (a : Half s m ps) (l : 0<x) (u : x<2*s) (c : cutZ ps x) :
    required s m ps := by
  obtain ⟨w,g,p,v,j⟩ := a.mirror.barX (x:=2*s-x) (by omega) (by omega) (by
    intro q h
    obtain ⟨r,f,rfl⟩ := List.mem_map.mp h
    have := c r f;simp only [M];omega)
  exact ⟨w,g,liftM v j⟩
theorem Half.chord (a : Half s m ps) (c : chord s ps) : required s m ps := by
  rcases c with ⟨_,l,u,g⟩|⟨_,l,u,g⟩|⟨_,l,u,g⟩
  · exact a.barX l u g
  · exact False.elim (a.noYbar l u g)
  exact a.barZ l u g
#print axioms Half.chord
end HalfNet
