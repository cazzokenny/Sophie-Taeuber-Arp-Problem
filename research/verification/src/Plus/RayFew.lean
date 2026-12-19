import Plus.RayCenter
open Poly Junction Peel Few
namespace HalfNet
open D
set_option maxHeartbeats 1800000
variable {s : Int} {k : Nat} {ps : List Box} {v w : V} {d : D}

theorem noStar (h : Dissection s k ps) (l : 3≤k) (u : k≤9)
    (a : deep s true v) : ¬star (runs ps v) := by
  obtain ⟨y,g⟩ := separator h l u
  simp only [deep,V.z] at a
  rintro (⟨f,t⟩|⟨f,t⟩|⟨f,t⟩|b|b)
  · apply g;refine ⟨.yp,v.y,by omega,by omega,?_⟩
    intro p m
    have := f p m;have := t p m;have := h.valid _ m
    simp only [Box.ok,V.z,stopAt,lineAt] at *;omega
  · apply g;refine ⟨.xp,v.x,by omega,by omega,?_⟩
    intro p m
    have := f p m;have := t p m;have := h.valid _ m
    simp only [Box.ok,V.z,stopAt,lineAt] at *;omega
  · apply g;refine ⟨.zp,v.x+v.y,by omega,by omega,?_⟩
    intro p m
    have := f p m;have := t p m;have := h.valid _ m
    simp only [Box.ok,V.z,stopAt,lineAt] at *;omega
  · exact y ⟨_,a,.inl b⟩
  exact y ⟨_,a,.inr b⟩

theorem findJoint (h : Dissection s k ps) (l : 3≤k) (u : k≤4) :
    ∃ v, junction s true ps v := by
  have b := hexMesh h u
  obtain ⟨v,d,a,r⟩ := internalRay h u
  rcases extend b a r with e|⟨w,_,t⟩
  · by_cases x : ray ps v (rev d)
    · rcases extend b a x with g|⟨w,_,t⟩
      · apply False.elim;apply noStar h l (by omega) a
        cases d <;> simp only [rev,star] at * <;> grind
      exact ⟨w,t⟩
    obtain ⟨p,m,y⟩ := notRay x
    exact ⟨v,a,entry b a m y (by rwa [show rev (rev d)=d by cases d <;> rfl])⟩
  exact ⟨w,t⟩

theorem forceCross (h : Dissection s k ps) (l : 3≤k) (u : k≤4) :
    k=4 ∧ ∃ v w d,Cross s true ps v w d := by
  have b := hexMesh h u
  obtain ⟨v,f⟩ := findJoint h l u
  have n := noStar h l (by omega) f.1
  obtain ⟨d,w,r,g,_⟩ := obstruction b f n
  have m := noStar h l (by omega) g.1
  have sz := sizeFour b f.2 g.2 (away r)
  exact ⟨h.count.symm.trans sz,v,w,d,f.1,g.1,r,char b f g r n m,char b g f (backward r) m n,
    beam b f.2 g.2 r⟩

theorem noThree : ¬Attainable 3 := by
  rintro ⟨_,_,h⟩
  have := (forceCross h (by decide) (by decide)).1
  omega
#print axioms noThree
end HalfNet
