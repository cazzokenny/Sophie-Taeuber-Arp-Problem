import Plus.RayFour
open Poly Junction Few
namespace HalfNet
open D
set_option maxHeartbeats 2000000
variable {ps : List Box} {s : Int} {m : Nat} {v w : V} {p : Box}

def hZ (v w : V) (t : Cell) : Nat :=
  if t.x<v.x ∧ t.z<v.z then 0
  else if w.x≤t.x ∧ w.z≤t.z then 1
  else if v.y≤t.y then 2 else 3

theorem hZones {wide : Bool} (g : Mesh s wide ps) (r : Cross s wide ps v w E) :
    Zones s wide ps (hZ v w) := by
  obtain ⟨a,b,c,f,u,k⟩ := r
  simp [fan,rev] at f u
  simp only [toward] at c
  constructor
  · intro p l t e x y
    have hp := g.ok p l
    have a1 := f.1 p l
    have a2 := f.2 p l
    have b1 := u.1 p l
    have b2 := u.2 p l
    have ab := k p l
    have opts : (p.b≤v.x ∧ p.f≤v.z) ∨ (w.x≤p.a ∧ w.z≤p.e) ∨
        (v.y≤p.c ∧ p.b≤w.x ∧ v.z≤p.e) ∨ (p.d≤v.y ∧ v.x≤p.a ∧ p.f≤w.z) := by
      simp only [Box.ok,stopAt,rev,V.z] at hp a1 a2 b1 b2 ab ⊢
      omega
    simp only [Box.has,hZ,V.z] at opts x y ⊢
    rcases opts with o|o|o|o <;> grind
  · exact ⟨_,(inWinBoth a W).1,by simp only [hZ,A,V.z];grind⟩
  · exact ⟨_,(inWinBoth b E).1,by simp only [hZ,A,V.z];grind⟩
  · exact ⟨_,(inWinBoth a E).1,by simp only [hZ,A,V.z];grind⟩
  · exact ⟨_,(inWinBoth a S).1,by simp only [hZ,A,V.z];grind⟩

theorem sameLow (a : interior s v) (b : interior s w) (y : v.y=w.y)
    (pos : 0<(lowBox s v).area) (ar : (lowBox s v).area=(lowBox s w).area) :
    lowBox s v=lowBox s w := by
  by_cases l : v.x≤w.x
  · apply included (lowOk a) (lowOk b) _ pos ar
    intro t;rw [lowIn a,lowIn b];rintro ⟨u,r,j⟩;exact ⟨u,by omega,by unfold V.z at *;omega⟩
  symm
  apply included (lowOk b) (lowOk a) _ (by omega) ar.symm
  intro t;rw [lowIn a,lowIn b];rintro ⟨u,r,j⟩;exact ⟨u,by omega,by unfold V.z at *;omega⟩

theorem Half.noEast (g : Half s m ps) (h : crossing s ps v w E) : False := by
  have z := hZones g.board h
  obtain ⟨a,b,c,_⟩ := h
  simp only [deep] at a b
  simp only [toward] at c
  have d := interiorM b
  have first : lowBox s v∈ps := by
    apply z.identify g.board z.zero (lowOk a)
    intro t;rw [lowIn a];simp only [inWin];unfold hZ;grind
  have last : M s (lowBox s (Mv s w))∈ps := by
    apply z.identify g.board z.one ((actionM s).ok _ (lowOk d))
    intro t
    have := t.low;have := t.high
    simp only [M,Mv,lowBox,V.z,Box.has,inWin,domain,hZ,interior] at b ⊢
    grind
  have i := (actionM s).iso (lowBox s (Mv s w))
  apply noncongruent g.part first last
  · intro l
    have := congrArg Box.a l
    simp only [M,lowBox,Mv,V.z] at this;unfold interior V.z at a;omega
  have A := g.area first
  have B := g.area last
  rw [←i.sameArea] at B
  have T := g.lo
  have J : (m:Int)≠0 := by omega
  have eq := Int.eq_of_mul_eq_mul_left J (A.trans B.symm)
  have pos : 0<(lowBox s v).area := by
    have := Int.mul_pos g.pos g.pos
    apply Int.lt_of_mul_lt_mul_left (a:=(m:Int)) (by grind) (by omega)
  rw [sameLow a d c.1 pos eq]
  exact i
end HalfNet
