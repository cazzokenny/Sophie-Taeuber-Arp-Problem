import Plus.StepArmThree
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


open HalfNet
variable {ps : List Box} {v : V} {i : Nat}

theorem Two.act {f : Box → Box} (A : Few.Action f) (u : Two s k ps i) :
    Two s k (ps.map f) i := by
  obtain ⟨w,b,c,x,y,l,r,m,n,p,q,a,X,Y,h,g⟩ := u
  refine ⟨w,b,c,_,_,_,_,m.map f,n.map f,moved A p,moved A q,?_,X.trans (A.iso _),
    Y.trans (A.iso _),by simpa,by simpa⟩
  intro t d z e j
  obtain ⟨t1,d1,rfl⟩ := List.mem_map.mp d
  obtain ⟨z1,e1,rfl⟩ := List.mem_map.mp e
  exact a _ d1 _ e1 ((A.iso _).trans (j.trans (A.iso _).symm))

theorem fromFull (g : Part s k (hex s) ps) (hp : IsPrime k) (big : 11≤k)
    (a : inside s v.x v.y) (h : full ps v) :
    ∃ i,4≤i ∧ 3*i≤k ∧ Two s k ps i := by
  obtain ⟨⟨xs,sx,X⟩,⟨ys,sy,Y⟩,⟨zs,sz,Z⟩⟩ := partOfY g a h
  have ab := separateLists g sy sx Y X (.inl (by simp [yA,yB]))
  have bc := separateLists g sz sy Z Y (.inr (.inl (by simp [yB,yC])))
  have ca := separateLists g sz sx Z X (.inr (.inr (by simp [yC,yA])))
  have L : 0<s := by unfold inside at a;omega
  obtain ⟨i,w,l,b,m,e,t⟩ := Junction.arbitraryY (primeFree hp) (by omega) a ⟨X.eq,Y.eq,Z.eq⟩
    (.inl (cutBoxes a).2.2.2)
  rcases t with t|t|t
  · exact paired Y X ab sy sx hp L big l b m e t.2 t.1
  · exact paired Z Y bc sz sy hp L big l b m e t.2 t.1
  exact paired Z X ca sz sx hp L big l b m e t.1 t.2

theorem fromReversed (g : Part s k (hex s) ps) (hp : IsPrime k) (big : 11≤k)
    (a : inside s v.x v.y) (h : reversedY ps v) :
    ∃ i,4≤i ∧ 3*i≤k ∧ Two s k ps i := by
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
  obtain ⟨i,l,b,t⟩ := fromFull w hp big (by simp only [inside] at *;omega) m
  have eq : invert ∘ invert=id := by
    funext x;cases x;simp [Function.comp,invert,turn]
  have u := t.act invertAction
  rw [List.map_map,eq,List.map_id] at u
  exact ⟨i,l,b,u⟩

end Arm05
