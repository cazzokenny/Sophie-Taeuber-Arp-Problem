import Plus.MateWindow
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
open Cut20
open Join20
namespace Mate20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable {N : Nat} {top : Bool} {d : Box}

variable {l : List Box} {P : Nat} {A B E₀ : Rat} {F₁ G₁ : Int → Rat}

variable (H : Frame p N s k t ps C D)
include H


/-- A seam in the completed frame means that every bounding rectangle
is on one side, with tiles present on each side. -/
def dividesAt (l : List Box) (U V : Box → Int) (c : Int) :=
  (∀ q∈l,V q≤c ∨ c≤U q) ∧ (∃ q∈l,V q≤c) ∧ (∃ q∈l,c≤U q)
def seam (ps : List Box) := ∃ c : Int,
    dividesAt (center ps) Box.a Box.b c ∨ dividesAt (center ps) Box.e Box.f c

theorem selected (U V L R : Box → Int) (F : Int → Int) (T : Box → Prop)
    (h : ∀ q∈center ps,rescale p s ((V q-U q)*(R q-L q))=
      rescale p s ((q.b-q.a)*(q.f-q.e)))
    (y : ∀ q∈center ps,(T q → F (V q)-F (U q)=V q-U q) ∧ (¬T q → F (V q)-F (U q)=0))
    (z : agg (fun q => (F (V q)-F (U q))*
      (mask (p+2) s (t-s) (R q)-mask (p+2) s (t-s) (L q))) (center ps)=0)
    (m : d∈center ps) (a : ¬T d) (n : q∈center ps) (b : T q) :
    tiny (p+2) (spanR s (R q-L q)) := by
  classical
  let w := fun q => if T q ∧ ¬quiet (p+2) s (t-s) (L q) (R q) then worth q else 0
  have f := noCharge H _ w z (by
    intro j i
    dsimp only [w]
    obtain ⟨u,v⟩ := y j i
    split
    · rename_i l
      rw [u l.1]
      have g := fullPrice H i;rw [←h _ i] at g
      exact ⟨.inr rfl,costMask (qLarge H) l.2 g⟩
    rename_i l
    refine ⟨.inl rfl,?_⟩
    apply (tiny.zero _).change
    by_cases r : T j
    · have o : quiet (p+2) s (t-s) (L j) (R j) := Classical.byContradiction fun d => l ⟨r,d⟩
      rw [mask,if_pos o.2,mask,if_pos o.1,Int.sub_self,Int.mul_zero,rescale,Rat.intCast_zero,show ((0:Nat):Rat)=0 by decide];grind
    rw [v r,Int.zero_mul,rescale,Rat.intCast_zero,show ((0:Nat):Rat)=0 by decide];grind)
    m (by unfold w;rw [if_neg (by grind)]) n
  have r : quiet (p+2) s (t-s) (L q) (R q) := by
    apply Classical.byContradiction
    intro j;unfold w at f
    rw [if_pos ⟨b,j⟩,worth] at f;split at f <;> omega
  exact (r.2.sub r.1).change (by rw [←spanSub,show R q-(t-s)-(L q-(t-s))=R q-L q by omega])

theorem twoHalves (U V L R : Box → Int) (c : Int)
    (h : ∀ q∈center ps,V q-U q>0 ∧ rescale p s ((V q-U q)*(R q-L q))=
      rescale p s ((q.b-q.a)*(q.f-q.e)))
    (z : ∀ F : Int → Int,agg (fun q => (F (V q)-F (U q))*
      (mask (p+2) s (t-s) (R q)-mask (p+2) s (t-s) (L q))) (center ps)=0)
    (v : dividesAt (center ps) U V c) (n : q∈center ps) :
    tiny (p+2) (spanR s (R q-L q)) := by
  obtain ⟨f,⟨a,i,x⟩,⟨b,j,y⟩⟩ := v
  rcases f q n with g|g
  · refine selected H U V L R (fun u => min u c) (fun q => V q≤c)
      (fun _ w => (h _ w).2) ?_ (z (fun u => min u c)) j (by have := (h b j).1;omega) n g
    intro d m;have := f d m;have := (h d m).1;dsimp only;omega
  refine selected H U V L R (fun u => max u c) (fun q => c≤U q)
    (fun _ w => (h _ w).2) ?_ (z (fun u => max u c)) i (by have := (h a i).1;omega) n g
  intro d m;have := f d m;have := (h d m).1;dsimp only;omega

theorem seamPole (v : seam ps) (m : q∈center ps) :
    tiny (p+2) (spanR s (q.b-q.a)) ∨ tiny (p+2) (spanR s (q.f-q.e)) := by
  obtain ⟨i,j⟩ := maskEnds H
  let G := mask (p+2) s (t-s)
  obtain ⟨c,z|z⟩ := v
  · right
    refine twoHalves H Box.a Box.b Box.e Box.f c ?_ ?_ z m
    · intro q n
      have := (centerOK H n).1;unfold Box.ok at this;exact ⟨by omega,rfl⟩
    intro F
    change agg (Mate20.piece F G) _=0
    rw [moment H];unfold G;rw [i,j];grind
  left
  refine twoHalves H Box.e Box.f Box.a Box.b c ?_ ?_ z m
  · intro q n
    have := (centerOK H n).1;unfold Box.ok at this
    exact ⟨by omega,by rw [Int.mul_comm]⟩
  intro F
  have g := moment H G F
  unfold G at g;rw [i,j,Int.sub_self,Int.zero_mul] at g
  unfold Mate20.piece at g
  simpa only [Int.mul_comm] using g
end Mate20
