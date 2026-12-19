import Plus.StepNarrowTen
open Poly hiding L R
open HalfNet HalfNet.D Net45 Junction
namespace Narrow04
set_option maxHeartbeats 9000000
variable {p q : Box} {v w u : V} {d : D} {s a b e : Int} {k : Nat}
variable {ps qs : List Box} {F : Gates} {x y z : V} {i j : D} {c : Graph} {cs : List Graph}

/-- The two cell descriptions of a continuous ray agree on tight polygons. -/
theorem toBeam (h : runs ps v d) : Beam (gate ps) v d := by
  rintro x t ⟨p,m,u⟩
  have := h _ m
  rcases t with rfl|t
  · cases d <;> simp only [stopAt,both,A,B,nxt,rev,Box.has,V.z] at * <;> omega
  cases d <;> simp only [stopAt,both,A,B,nxt,rev,Box.has,V.z,toward] at * <;> omega

theorem toWall (u : toward v d w) (h : bridge ps v w d) : Wall (gate ps) v d w := by
  refine ⟨u,?_⟩
  rintro x t r ⟨p,m,k⟩
  have := h _ m
  rcases t with rfl|t
  · cases d <;> simp only [stopAt,both,A,B,nxt,rev,Box.has,V.z,toward] at * <;> omega
  cases d <;> simp only [stopAt,both,A,B,nxt,rev,Box.has,V.z,toward] at * <;> omega

theorem toArms (h : fan (runs ps v) d) : Arms (gate ps) v d := by
  constructor <;> apply toBeam <;> cases d <;> simp [fan,nxt,rev] at * <;> grind

theorem toLine (ok : ∀p∈ps,p.ok)
    (u : Deep (hex s) v) (l : Beam (gate ps) v d) (r : Beam (gate ps) v (rev d)) :
    containsChord s ps := by
  have A := Arm05.runOfBeam ok l
  have B := Arm05.runOfBeam ok r
  simp only [Deep,hex,V.z] at u
  cases d
  all_goals
    first
    | exact ⟨.xp,v.x,by omega,by omega,by
        intro q m;have := A q m;have := B q m;have := ok q m
        simp only [Box.ok,stopAt,rev,V.z,lineAt] at *;omega⟩
    | exact ⟨.yp,v.y,by omega,by omega,by
        intro q m;have := A q m;have := B q m;have := ok q m
        simp only [Box.ok,stopAt,rev,V.z,lineAt] at *;omega⟩
    | exact ⟨.zp,v.x+v.y,by omega,by omega,by
        intro q m;have := A q m;have := B q m;have := ok q m
        simp only [Box.ok,stopAt,rev,V.z,lineAt] at *;omega⟩

theorem noStarAt (n : ¬HasChord s (gate ps)) (h : NoFullY s (gate ps))
    (a : deep s true v) : ¬star (runs ps v) := by
  rintro (⟨f,t⟩|⟨f,t⟩|⟨f,t⟩|b|b)
  · exact n ⟨_,a,E,toBeam f,toBeam t⟩
  · exact n ⟨_,a,N,toBeam f,toBeam t⟩
  · exact n ⟨_,a,L,toBeam f,toBeam t⟩
  · exact h _ a E (toBeam b.1) ⟨toBeam b.2.1,toBeam b.2.2⟩
  exact h _ a W (toBeam b.1) ⟨toBeam b.2.1,toBeam b.2.2⟩

end Narrow04
