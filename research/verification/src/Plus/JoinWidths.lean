import Plus.JoinCover
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
open Cut20
namespace Join20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable {N : Nat} {top : Bool} {d : Box}


theorem byCount {l : List Rect.Box} (f : Rect.equal N l) (h : Rect.covers l) :
    l.length=N := by
  have e : (N:Rat)*total l (Rect.weight id id)=l.length := by
    clear h
    induction l with
    | nil => simp [Contact.nil]
    | cons r l ih =>
      have y : (N:Rat)*r.w*r.h=1 := f r List.mem_cons_self
      have z : Rect.weight id id r=r.w*r.h := rfl
      rw [Contact.cons,z,List.length_cons,Rat.natCast_add]
      have := ih (fun q a => f _ (List.mem_cons_of_mem r a))
      rw [show ((1:Nat):Rat)=1 by decide];grind
  rw [Rect.integration h id id] at e;dsimp only [id] at e
  have z : ((l.length:Nat):Rat)=(N:Rat) := by grind
  exact Rat.natCast_inj.mp z

theorem angles (v : moves q) (u : moves d) (x : breadth q=breadth d)
    (y : q.d-q.c=d.d-d.c) : anyOrder q d := by
  unfold moves alongX alongZ at v u
  unfold breadth alongX at x
  suffices y : sameDims q d ∨ sameDims (turn (turn (mirror q))) d by
    exact y.imp_right (fun z => .inr (.inr (.inr (.inr z))))
  simp only [sameDims,X,Y,Z,turn,mirror]
  split at x <;> split at x <;> omega

def unique (ps : List Box) := ps.Pairwise (fun a b => ¬Cong a b)

theorem joinedOrder (d : unique ps) :
    unique ((ps.filter (takePart true))++(ps.filter (takePart false))) := by
  let l := ps.filter (fun q => decide (moves q))
  have i : unique l := List.Pairwise.filter _ d
  have a := List.filter_append_perm band l
  have j : unique (l.filter band ++ l.filter (fun q => !band q)) :=
    (List.Perm.pairwise_iff (R:=fun a b => ¬Cong a b) (fun v e => v e.symm) a).mpr i
  unfold l at j
  rw [List.filter_filter,List.filter_filter] at j
  unfold takePart
  simpa [Bool.and_comm] using j

variable (J : Assembly p N s k t ps)
include J

theorem square (top : Bool) : Rect.Square N (sheet s k t top ps) :=
  ⟨J.lower,byCount (sheetEqual J top) (sheetCovers J top),
   sheetOK J top,sheetEqual J top,sheetCovers J top⟩

theorem equalWidth (m : q∈ps) (v : moves q) (n : d∈ps) (u : moves d)
    (e : (tileRect s k t q).w=(tileRect s k t d).w) : Cong q d := by
  have a := J.grid.areas _ m;have b := J.grid.areas _ n
  have := J.size
  have c := Int.eq_of_mul_eq_mul_left (show (p:Int)≠0 by omega) (a.trans b.symm)
  have x : breadth q=breadth d := Rat.intCast_inj.mp (by rw [←rectWidth J,←rectWidth J,e])
  have i := normalizedArea J m v
  have j := normalizedArea J n u
  rw [x] at i
  have t1 := (fitsFrame J n u).2.1
  have t2 := J.lower
  have z := Int.mul_pos (show 0<(N:Int) by omega) (show 0<breadth d by omega)
  have y := Int.eq_of_mul_eq_mul_left (Int.ne_of_gt z) (i.trans j.symm)
  exact widthsComplete q d c (angles v u x y)

theorem distinct (d : unique ps) :
    (sheet s k t true ps++sheet s k t false ps).Pairwise (fun a b => a.w≠b.w) := by
  unfold sheet
  rw [←List.map_append,List.pairwise_map]
  have h (q : Box) (m : q∈ps.filter (takePart true)++ps.filter (takePart false)) :
      q∈ps ∧ moves q := by
    rcases List.mem_append.mp m with i|i <;>
      obtain ⟨x,y⟩ := List.mem_filter.mp i <;> exact ⟨x,(taken.mp y).1⟩
  exact List.Pairwise.imp_of_mem (fun m n u w => u (equalWidth J (h _ m).1 (h _ m).2
    (h _ n).1 (h _ n).2 w)) (joinedOrder d)
end Join20
