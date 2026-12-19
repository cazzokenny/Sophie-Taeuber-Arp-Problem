import Plus.StepTenSmall
open Poly Peel Junction HalfNet Arm05 
open Few (SepX SepY SepZ Part Central)
namespace Ten04
set_option maxHeartbeats 4000000
variable {p q r : Box} {s w h t : Int} {ps qs : List Box} {v : V} {i j : Nat}

theorem pairedTen (P : Part s 10 p ps) (Q : Part s 10 q qs) (x : Few.Apart ps qs)
    (pos : 0<s) (a : 1≤i) (b : 3*i≤10)
    (eq : (10:Nat)*w=3*(i:Int)*s) (m : Cong (tile w s 0) p) (n : Cong (tile w s 0) q) : False := by
  have t := P.armLength pos eq m
  have y := Q.armLength pos eq n
  have z : Central (tile w s 0) := by simp only [Central,tile];omega
  have u := P.noTwo (Few.symmetric m z) pos (by decide)
  have j : i≠1 := by
    intro h
    have e := P.single (by omega)
    have f := Q.single (by omega)
    exact x p (by rw [e];simp) q (by rw [f];simp) (m.symm.trans n)
  have i3 : i=3 := by omega
  rw [i3] at eq t
  exact absent pos (by norm_cast at eq) m ⟨ps,P,t⟩

theorem fullImpossible (g : Part s 10 (hex s) ps)
    (a : inside s v.x v.y) (h : full ps v) :
    False := by
  obtain ⟨⟨xs,sx,X⟩,⟨ys,sy,Y⟩,⟨zs,sz,Z⟩⟩ := partOfY g a h
  have ab := separateLists g sy sx Y X (.inl (by simp [yA,yB]))
  have bc := separateLists g sz sy Z Y (.inr (.inl (by simp [yB,yC])))
  have ca := separateLists g sz sx Z X (.inr (.inr (by simp [yC,yA])))
  have L : 0<s := by unfold inside at a;omega
  obtain ⟨i,w,l,b,_,e,t⟩ := Junction.arbitraryY free10 (by decide) a ⟨X.eq,Y.eq,Z.eq⟩
    (.inl (cutBoxes a).2.2.2)
  rcases t with t|t|t
  · exact pairedTen Y X ab L l b e t.2 t.1
  · exact pairedTen Z Y bc L l b e t.2 t.1
  exact pairedTen Z X ca L l b e t.1 t.2

theorem revImpossible (g : Part s 10 (hex s) ps)
    (a : inside s v.x v.y) (h : reversedY ps v) :
    False := by
  have w := moved invertAction g
  rw [show invert (hex s)=hex s by simp [invert,hex,turn]] at w
  have m : full (ps.map invert) ⟨-v.x,-v.y⟩ := by
    refine ⟨?_,?_,?_⟩
    all_goals
      intro p n
      obtain ⟨r,f,rfl⟩ := List.mem_map.mp n
      have := h.1 r f
      have := h.2.1 r f
      have := h.2.2 r f
      simp only [stopAt,invert,turn,V.z] at *;omega

  exact fullImpossible w (by simp only [inside] at *;omega) m

theorem noTenY (g : Dissection s 10 ps) : ¬Net45.ContainsY s ps := by
  intro e
  obtain ⟨v,a,h|h⟩ := beams g.valid e
  · exact fullImpossible (whole g) a h
  exact revImpossible (whole g) a h

#print axioms absent
#print axioms noTenY

end Ten04
