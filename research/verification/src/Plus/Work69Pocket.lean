import Plus.Work69Marked
open Poly hiding L R step
open HalfNet HalfNet.D Net45 Ring65
open Floor69 (Bulk Heavy)
namespace Crown69
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

def Pocket (s : Int) (k : Nat) (j a b c d : D) :=
  ∃F v w x y,Bulk s F ∧ Shell s k F v w x y E j W S a b c d

theorem pocketOf (u : Frame s k F v w x y E j W S) (m : Bulk s F)
    (a : Beam F v r₁) (b : Beam F w r₂) (c : Beam F x r₃) (z : Beam F y r₄) :
    Pocket s k j r₁ r₂ r₃ r₄ :=
  ⟨_,_,_,_,_,m,u.land.meter,u.a,u.b,u.c,u.z,u.ab,u.bc,u.cz,u.za,a,b,c,z⟩

theorem halfMark (r : Pocket s k N r₁ r₂ r₃ r₄) :
    Pocket s k N (rev r₃) (rev r₄) (rev r₁) (rev r₂) := by
  obtain ⟨_,_,_,_,_,tag,a⟩ := r;exact ⟨_,_,_,_,_,tag.neg,a.roll.roll.neg⟩

theorem flipMarkP (r : Pocket s k N r₁ r₂ r₃ r₄) :
    Pocket s k N (rev (rd r₁)) (rev (rd r₄)) (rev (rd r₃)) (rev (rd r₂)) := by
  obtain ⟨_,_,_,_,_,tag,a⟩ := r;exact ⟨_,_,_,_,_,tag.reflect.neg,a.mirror.neg⟩


theorem flipMarkT (r : Pocket s k L r₁ r₂ r₃ r₄) :
    Pocket s k L (tilt r₂) (tilt r₁) (tilt r₄) (tilt r₃) := by
  obtain ⟨_,_,_,_,_,tag,a⟩ := r;exact ⟨_,_,_,_,_,tag.reflect.neg.rot.rot,a.roll.mirror.neg.rot.rot⟩

end Crown69
