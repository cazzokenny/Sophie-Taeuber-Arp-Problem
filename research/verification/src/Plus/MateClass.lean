import Plus.MateResult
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


/- In an arbitrary residue class the total charge is 0 modulo p+2,
including the completed corners. The scale can be 1 or p+2. -/
theorem stretchPrice (p : Nat) (s x y a : Int) (i : 0<s) (j : 0<a) :
    rescale p (s*a) (a*a*x*y)=rescale p s (x*y) := by
  have z := Int.mul_pos i j
  have h : ((↑(s*a:Int)):Rat)≠0 := by have := Rat.intCast_pos.mpr z;grind
  apply Two20.mulCancel h
  apply Two20.mulCancel h
  rw [scaledCancel _ z, Rat.intCast_mul s a]
  have w := scaledCancel p i (x*y)
  calc
    _ = (p*(↑(x*y:Int):Rat))*(a:Rat)*a := by simp only [Rat.intCast_mul];grind
    _ = _ := by rw [←w];grind

theorem maskedPrice (l : Large (p+2)) (s u x y z : Int)
    (r : tiny (p+2) (rescale p s (x*(z-y)))) :
    tiny (p+2) (rescale p s (x*(mask (p+2) s u z-mask (p+2) s u y))) := by
  by_cases b : quiet (p+2) s u y z
  · rw [mask,if_pos b.2,mask,if_pos b.1,Int.sub_self,Int.mul_zero]
    apply (tiny.zero _).change;rw [rescale,Rat.intCast_zero];grind
  have e := costMask (N:=0) (x:=x) l b (r.change (by simp;grind))
  exact e.change (by simp;grind)

variable (H : Frame p N s k t ps C D)
include H

/-- If a tile has both endpoints in a given class then every tile does. -/
theorem propagate (A B L R : Box → Int)
    (h : ∀ q∈center ps, (B q-A q)*(R q-L q)=(q.b-q.a)*(q.f-q.e))
    (g : ∀ F : Int → Int,agg (fun q => (B q-A q)*(F (R q)-F (L q))) (center ps)=
      (t+k-(t-s))*(F (t+k)-F (t-s)))
    (j : 0<a) (m : d∈center ps) (b : quiet (p+2) (s*a) u (L d) (R d))
    (n : q∈center ps) : quiet (p+2) (s*a) u (L q) (R q) := by
  classical
  let G := mask (p+2) (s*a) u
  let w := fun x => if quiet (p+2) (s*a) u (L x) (R x) then 0 else worth x
  let f := fun x => (B x-A x)*(G (R x)-G (L x))
  have price (x) (r : x∈center ps) :
      tiny (p+2) (rescale p s ((B x-A x)*(R x-L x))-(worth x:Rat)) := by
    rw [h _ r];exact fullPrice H r
  have v (x) (r : x∈center ps) :
      tiny (p+2) (rescale p s (f x)-(w x:Rat)) := by
    unfold w f G
    split
    · rename_i d
      rw [mask,if_pos d.2,mask,if_pos d.1,Int.sub_self,Int.mul_zero]
      apply (tiny.zero _).change;simp [rescale];grind
    rename_i d
    rw [←stretchPrice _ _ _ _ a H.grid.side j]
    apply costMask (qLarge H) d
    rw [stretchPrice _ _ _ _ _ H.grid.side j]
    exact price x r
  have y := totalResidue _ worth _ price
  have gy := g (fun x => x)
  rw [gy,totalWorth H] at y
  have r : tiny (p+2) (rescale p s ((t+k-(t-s))*(t+k-(t-s)))) := by
    exact (y.add (tiny.of (Rect.one (p+2)))).change (by simp;grind)
  have z : tiny (p+2) (rescale p s (agg f (center ps))) := by
    unfold f G
    rw [g,←stretchPrice _ _ _ _ a H.grid.side j]
    apply maskedPrice (qLarge H)
    rw [stretchPrice _ _ _ _ _ H.grid.side j]; exact r
  have l : tiny (p+2) (points w (center ps):Rat) :=
    (z.sub (totalResidue _ _ _ v)).change (by grind)
  have c := (comparison w (center ps) (by intro q _; unfold w; split <;> simp)).2
  have i := (c _ m).2 (by unfold w;rw [if_pos b])
  rw [totalWorth H] at i
  apply Classical.byContradiction
  intro e
  apply Junction.nondiv ((c _ n).1 ?_) i l.divides
  unfold w;rw [if_neg e,worth];split <;> decide


theorem allSpans (A B L R : Box → Int)
    (h : ∀ q∈center ps,(B q-A q)*(R q-L q)=(q.b-q.a)*(q.f-q.e))
    (g : ∀ F : Int → Int,agg (fun q => (B q-A q)*(F (R q)-F (L q))) (center ps)=
      (t+k-(t-s))*(F (t+k)-F (t-s)))
    (left : ∃ c∈center ps,L c=t-s) (right : ∃ c∈center ps,R c=t+k)
    (j : 0<a) (m : d∈center ps) (v : tiny (p+2) (spanR (s*a) (R d-L d))) :
    tiny (p+2) (spanR (s*a) (s+k)) ∧
    ∀ q∈center ps,tiny (p+2) (spanR (s*a) (R q-L q)) := by
  have f (q) (n : q∈center ps) := propagate H A B L R h g j m
    (u:=L d) ⟨(tiny.zero _).change (by simp [spanR]),v⟩ n
  obtain ⟨c,i,x⟩ := left
  obtain ⟨b,o,y⟩ := right
  refine ⟨((f b o).2.sub (f c i).1).change ?_,fun q n =>
    ((f q n).2.sub (f q n).1).change ?_⟩
  · rw [←spanSub,x,y];congr 1;omega
  · rw [←spanSub];congr 1;omega

theorem verticalSpans (j : 0<a) (m : d∈center ps) (v : tiny (p+2) (spanR (s*a) (d.f-d.e))) :
    tiny (p+2) (spanR (s*a) (s+k)) ∧
    ∀ q∈center ps,tiny (p+2) (spanR (s*a) (q.f-q.e)) := by
  obtain ⟨i,r⟩ := fixedPair H
  obtain ⟨_,_,_,x,y,_⟩ := H.coords
  exact allSpans H Box.a Box.b Box.e Box.f (fun _ _ => rfl)
    (fun F => moment H id F) ⟨D,r,y⟩ ⟨C,i,x⟩ j m v

theorem horizontalSpans (j : 0<a) (m : d∈center ps) (v : tiny (p+2) (spanR (s*a) (d.b-d.a))) :
    tiny (p+2) (spanR (s*a) (s+k)) ∧
    ∀ q∈center ps,tiny (p+2) (spanR (s*a) (q.b-q.a)) := by
  obtain ⟨i,r⟩ := fixedPair H
  obtain ⟨_,_,x,_,_,y⟩ := H.coords
  refine allSpans H Box.e Box.f Box.a Box.b (fun _ _ => Int.mul_comm _ _) ?_
    ⟨C,i,x⟩ ⟨D,r,y⟩ j m v
  intro F
  have ef := moment H F id
  unfold Mate20.piece at ef
  simpa only [id,Int.mul_comm] using ef

end Mate20
