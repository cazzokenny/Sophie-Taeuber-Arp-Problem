import Plus.StepArmChildren
import Plus.StepArmTrim
open Poly Peel Junction
open Few (SepX SepY SepZ Part Central)
namespace Arm05
set_option maxHeartbeats 2200000
variable {p q r : Box} {s w h : Int} {k : Nat}


variable {ps : List Box}

theorem Third.absent (z : 0<s) (hp : IsPrime k) (l : 11≤k) (t : Third s k w h)
    (G : Bar s k 3 w h) : False := by
  obtain ⟨a,b,_,_,c⟩ := G.data z (by omega)
  have m : (k:Int)*(w*h)=9*s^2 := by norm_cast at c
  obtain ⟨ps,g,n⟩ := G
  exact noArm g (t.size hp l z a b m) n (.refl _)

theorem Fourth.noSide (z : 0<s) (hp : IsPrime k) (l : 11≤k) (t : Fourth s k w h)
    (G : Part s k (tile w h 0) ps) (e : ps.length=4) : ¬Side ps w h := by
  intro u
  obtain ⟨x,y,b,j⟩ := trim z (by omega) G e (by decide) (by decide) u
  have d : (4*x=3*w ∧ y=h) ∨ (x=w ∧ 4*y=3*h) := by norm_cast at j
  exact (t.smaller d).absent z hp l b

theorem fifthChild (z : 0<s) (W : 17*w=15*s) (G : Part s 17 (tile w s 0) ps)
    (e : ps.length=5) (t : Side ps w s) :
    ∃ x y xs, Fourth s 17 x y ∧ Part s 17 (tile x y 0) xs ∧ xs.length=4 ∧ ¬Side xs x y := by
  obtain ⟨x,y,⟨xs,b,j⟩,f⟩ := trim z (by decide) G e (by decide) (by decide) t
  have d : Fourth s 17 x y := by
    norm_cast at f
    rcases f with u|u
    · exact .inl ⟨.inr rfl,by norm_cast;omega,u.2⟩
    exact .inr ⟨rfl,by omega,by omega⟩
  exact ⟨x,y,xs,d,b,j,d.noSide z Net45.p17 (by decide) b j⟩

def FixedFour (s : Int) (k : Nat) :=
  ∃ w h ps,Fourth s k w h ∧ Part s k (tile w h 0) ps ∧ ps.length=4 ∧ ¬Side ps w h

theorem fixedOfTwo (z : 0<s) (m : k=13 ∨ k=17) (g : Two s k ps 4) : FixedFour s k := by
  obtain ⟨w,_,a,p,_,us,_,_,_,u,_,_,q,_,f,_⟩ := g
  have h : Bar s k 4 w s := (packedIff q).mpr ⟨us,u,f⟩
  obtain ⟨xs,t,e⟩ := h
  have o : Fourth s k w s := .inl ⟨m,by norm_cast at a,rfl⟩
  have hp : IsPrime k := by rcases m with rfl|rfl;exact Net45.p13;exact Net45.p17
  exact ⟨w,s,xs,o,t,e,o.noSide z hp (by omega) t e⟩

#print axioms Third.absent
#print axioms Fourth.noSide
#print axioms fifthChild

end Arm05
