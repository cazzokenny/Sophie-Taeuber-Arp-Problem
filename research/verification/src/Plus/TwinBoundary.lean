import Plus.TwinTile
open Poly Poly.Edge Contact Fork
namespace Two20
set_option maxHeartbeats 3400000
set_option linter.unusedSectionVars false
variable {p : Nat} {x y z a b c d : Rat}

variable {s : Int} {ps : List Box} {q C D : Box} {i : Axis}

theorem axisJ (hs : 0<s) (ok : ∀ q∈ps,q.ok) (cov : Covers (hex s) ps)
    (a : Nat) (w : Int → Int) : agg (fun q => J w (axes a q)) ps=J w (hex s) := by
  have cv : Covers (axes a (hex s)) (ps.map (axes a)) := by
    intro t
    have mt (l : List Box) : mass t (l.map (axes a)) = mass (change a t) l := by
      induction l with
      | nil => rfl
      | cons p l ih => simp only [List.map_cons,mass,transform,ih]
    rw [mt,transform,cov]
  have hh : axes a (hex s) = hex s := by
    unfold axes;split
    · rfl
    split <;> simp [hex,mirror,swapZ]
  rw [hh] at cv
  have trans : agg (fun p => J w (axes a p)) ps = agg (J w) (ps.map (axes a)) := by
    clear cv ok cov
    induction ps with
    | nil => rfl
    | cons p l ih => simp only [List.map_cons,agg,ih]
  rw [trans]
  apply valuation (by simp only [hex,Box.ok];omega) _ cv
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact preserve a q (ok q hq)

/-- Clear denominators only on the finitely many levels actually used by the tiling. -/
theorem clearLevels (T : List Int) (w : Int → Rat) :
    ∃ r : Rat, 0<r ∧ ∃ f : Int → Int, ∀ t∈T,(f t:Rat)=r*w t := by
  induction T with
  | nil => exact ⟨1,by decide,fun _ => 0,by simp⟩
  | cons a T ih =>
    obtain ⟨r,k,f,c⟩ := ih
    let x := r*w a
    let d := x.den
    refine ⟨r*d,Rat.mul_pos k (Rat.natCast_pos.mpr x.den_pos),fun t =>
      if t=a then x.num else f t*d,?_⟩
    intro t h; dsimp only
    by_cases e : t=a
    · subst t;rw [if_pos rfl,←O.reduced];unfold d x;grind
    rw [if_neg e,Rat.intCast_mul,Rat.intCast_natCast,c t ((List.mem_cons.mp h).resolve_left e)]
    grind

theorem scaleJ (r : Rat) (w : Rat → Rat) (f : Int → Int) (k : Rat) (q : Box)
    (a : (f q.a:Rat)=k*w (q.a*r)) (b : (f q.b:Rat)=k*w (q.b*r)) :
    score w (row r q)*k=(J f q:Rat)*r := by
  simp only [score,row,J,upper,lower,Rat.intCast_sub,Rat.intCast_mul,a,b];grind

theorem scaleTotal (L : List Box) (a : Nat) (r : Rat) (w : Rat → Rat) (f : Int → Int) (k : Rat)
    (v : ∀ q∈L, (f (axes a q).a:Rat)=k*w ((axes a q).a*r) ∧
                  (f (axes a q).b:Rat)=k*w ((axes a q).b*r)) :
    total L (fun q => score w (row r (axes a q)))*k=
      (agg (fun q => J f (axes a q)) L:Rat)*r := by
  induction L with
  | nil => simp [nil,agg]
  | cons q L ih =>
    rw [List.forall_mem_cons] at v
    have h := scaleJ r w f k _ v.1.1 v.1.2
    have t := ih v.2
    simp only [cons,agg,Rat.intCast_add];grind

theorem frameScore (hs : 0<s) (w : Rat → Rat) :
    score w (row (s:Rat)⁻¹ (hex s))=w 1-w (-1) := by
  have e := Rat.mul_inv_cancel (s:Rat) (by have := Rat.intCast_pos.mpr hs;grind)
  have h : -(s:Rat)*(s:Rat)⁻¹= -1 := by grind
  have x : upper (hex s)=s := by simp [hex,upper]
  have y : lower (hex s)=s := by simp [hex,lower]
  simp only [score,row,x,y];simp only [hex,Rat.intCast_neg,h,e];grind

theorem allWeights (g : EqualGrid s p ps) (i : Axis) (w : Rat → Rat) :
    total ps (fun q => score w (tile s q i))=w 1-w (-1) := by
  let r := (s:Rat)⁻¹
  let a := number i
  let T := s :: -s :: (ps.map (fun q => (axes a q).a) ++ ps.map (fun q => (axes a q).b))
  obtain ⟨k,t,f,v⟩ := clearLevels T (fun x => w (x*r))
  have c (q) (h : q∈ps) : (f (axes a q).a:Rat)=k*w ((axes a q).a*r) ∧
                  (f (axes a q).b:Rat)=k*w ((axes a q).b*r) :=
    ⟨v _ (by simp only [T,List.mem_cons,List.mem_append];exact .inr (.inr (.inl (List.mem_map_of_mem h)))),
     v _ (by simp only [T,List.mem_cons,List.mem_append];exact .inr (.inr (.inr (List.mem_map_of_mem h))))⟩
  apply Peel.canc t
  rw [←frameScore g.side w]
  have h := scaleTotal ps a r w f k c
  rw [axisJ g.side g.ok g.cover] at h
  exact h.trans (scaleJ r w f k (hex s) (v _ (by simp [T,hex])) (v _ (by simp [T,hex]))).symm
end Two20
