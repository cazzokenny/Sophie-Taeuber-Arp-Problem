import Plus.RayFour
open Poly Junction Few
namespace HalfNet
open D
set_option maxHeartbeats 2000000
variable {ps : List Box} {s : Int} {m : Nat} {v w : V} {p : Box}

def vZ (v w : V) (t : Cell) : Nat :=
  if t.y<v.y ∧ t.z<v.z then 0
  else if w.y≤t.y ∧ w.z≤t.z then 1
  else if v.x≤t.x then 2 else 3

theorem vZones (g : Half s m ps) (r : crossing s ps v w N) :
    Zones s false ps (vZ v w) := by
  obtain ⟨a,b,c,f,u,k⟩ := r
  simp [fan,rev] at f u
  simp only [toward] at c
  constructor
  · intro p l t e x y
    have hp := g.part.ok p l
    have a1 := f.1 p l
    have a2 := f.2 p l
    have b1 := u.1 p l
    have b2 := u.2 p l
    have ab := k p l
    have opts : (p.d≤v.y ∧ p.f≤v.z) ∨ (w.y≤p.c ∧ w.z≤p.e) ∨
        (v.x≤p.a ∧ p.d≤w.y ∧ v.z≤p.e) ∨ (p.b≤v.x ∧ v.y≤p.c ∧ p.f≤w.z) := by
      simp only [Box.ok,stopAt,rev,V.z] at hp a1 a2 b1 b2 ab ⊢
      omega
    simp only [Box.has,vZ,V.z] at opts x y ⊢
    rcases opts with o|o|o|o <;> grind
  · exact ⟨_,(covered a W).1,by simp only [vZ,A,V.z];grind⟩
  · exact ⟨_,(covered b E).1,by simp only [vZ,A,V.z];grind⟩
  · exact ⟨_,(covered a E).1,by simp only [vZ,A,V.z];grind⟩
  · exact ⟨_,(covered a D.L).1,by simp only [vZ,A,V.z];grind⟩

def floorBox (v : V) : Box := ⟨0,v.z,0,v.y,0,v.z⟩
def eastBox (s : Int) (v w : V) : Box := ⟨v.x,2*s,0,w.y,v.z,2*s⟩

theorem northArea (g : Half s m ps) (h : crossing s ps v w N) :
    4*v.y*(2*v.x+v.y)=3*s^2 ∧
    4*(2*w.y*(2*s-v.x)-w.y^2-v.y^2)=3*s^2 ∧
    (8*(s-w.y)*(2*s-v.x-w.y)=3*s^2 ∨ 4*(3*s^2-4*s*w.y+w.y^2-v.x^2)=3*s^2) := by
  have z := vZones g h
  obtain ⟨a,b,c,_⟩ := h
  simp only [deep] at a b
  simp only [toward] at c
  have len := (occupy g.board z).1
  rw [g.len] at len
  subst m
  have first : floorBox v∈ps := by
    apply z.identify g.board z.zero
    · simp only [Box.ok,floorBox,interior,V.z] at a ⊢;omega
    intro t
    have := t.low;have := t.high
    simp only [Box.has,inWin,domain,floorBox,interior,V.z,vZ] at a ⊢
    grind
  have second : highBox s w∈ps := by
    apply z.identify g.board z.one (highOk b)
    intro t;rw [highIn b];simp only [inWin];unfold vZ;grind
  have third : eastBox s v w∈ps := by
    apply z.identify g.board z.two
    · simp only [Box.ok,eastBox,interior,V.z] at a b ⊢;omega
    intro t
    have := t.low;have := t.high
    simp only [Box.has,inWin,domain,eastBox,interior,V.z,vZ] at a b ⊢
    grind
  have x := g.area first
  have y := g.area third
  have t := g.area second
  simp only [Box.area,highBox,eastBox,floorBox,V.z,show ((4:Nat):Int)=4 by rfl] at x y t
  refine ⟨by grind,by grind,?_⟩
  by_cases u : 0≤w.x+w.y-s
  · rw [show max 0 (w.x+w.y-s)=w.x+w.y-s by omega] at t;left;grind
  rw [show max 0 (w.x+w.y-s)=0 by omega] at t;right;grind

theorem Half.noNorth (g : Half s m ps) (h : crossing s ps v w N) : False := by
  obtain ⟨x,y,t⟩ := northArea g h
  have p := Peel.castPos g.pos
  let a := (v.y:Rat)/s
  let b := (w.y:Rat)/s
  let c := (v.x:Rat)/s
  have A : a*s=v.y := Rat.div_mul_cancel (by grind)
  have B : b*s=w.y := Rat.div_mul_cancel (by grind)
  have C : c*s=v.x := Rat.div_mul_cancel (by grind)
  have a0 : 0<a := Peel.small p (by have := Peel.castPos h.1.2.1;grind)
  apply doubleVertical (b:=b) (c:=c) a0
  · have l := congrArg (fun i : Int => (i:Rat)) x
    simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat,←A,←C] at l
    apply Peel.canc (Rat.mul_pos p p);grind
  · have l := congrArg (fun i : Int => (i:Rat)) y
    simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat,←A,←B,←C] at l
    apply Peel.canc (Rat.mul_pos p p);grind
  rcases t with t|t
  · left
    have l := congrArg (fun i : Int => (i:Rat)) t
    simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat,←B,←C] at l
    apply Peel.canc (Rat.mul_pos p p);grind
  right
  have l := congrArg (fun i : Int => (i:Rat)) t
  simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat,←B,←C] at l
  apply Peel.canc (Rat.mul_pos p p);grind
end HalfNet
