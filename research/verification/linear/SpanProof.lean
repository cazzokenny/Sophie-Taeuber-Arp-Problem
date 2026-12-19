import SpanSearch
open Polygon72 Search74 Rename79 Batch79 Net45
namespace Blocks84
set_option maxHeartbeats 3400000
variable {r k i j n : Nat} {w : Word} {A B : MapWords} {π : List Nat}

def valid (r : Nat) (w : Word) := 3≤w.length ∧ w.length≤5 ∧ r∈w

theorem spin3 {a b c : Nat} : (edges [b,c,a]).Perm (edges [a,b,c]) :=
  List.perm_append_singleton (a:=(a,b)) (l:=[(b,c),(c,a)])
theorem spin5 {a b c d e : Nat} : (edges [b,c,d,e,a]).Perm (edges [a,b,c,d,e]) :=
  List.perm_append_singleton (a:=(a,b)) (l:=[(b,c),(c,d),(d,e),(e,a)])

theorem origin (w : Word) (r : Nat) :
    ∃t : Word,valid r w → (edges w).Perm (edges (opening r t)) := by
  by_cases u : valid r w
  · obtain ⟨a,b,m⟩ := u
    match w with
    | [x,y,z] =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · exact ⟨[y,z],fun _ => .refl _⟩
      · exact ⟨[z,x],fun _ => spin3.symm⟩
      exact ⟨[x,y],fun _ => spin3⟩
    | [x,y,z,p] =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl
      · exact ⟨[y,z,p],fun _ => .refl _⟩
      · exact ⟨[z,p,x],fun _ => Quads83.rotate.symm⟩
      · exact ⟨[p,x,y],fun _ => Quads83.rotate.trans Quads83.rotate⟩
      exact ⟨[x,y,z],fun _ => Quads83.rotate⟩
    | [x,y,z,p,q] =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl
      · exact ⟨[y,z,p,q],fun _ => .refl _⟩
      · exact ⟨[z,p,q,x],fun _ => spin5.symm⟩
      · exact ⟨[p,q,x,y],fun _ => spin5.symm.trans spin5.symm⟩
      · exact ⟨[q,x,y,z],fun _ => spin5.trans spin5⟩
      exact ⟨[x,y,z,p],fun _ => spin5⟩
    | [] | [_] | [_,_] | _::_::_::_::_::_::_ => simp at a b
  exact ⟨[],fun h => (u h).elim⟩

noncomputable def segment (r : Nat) (w : Word) := Classical.choose (origin w r)

theorem edgePerm (q : valid r w) :
    (edges w).Perm (edges (opening r (segment r w))) :=
  Classical.choose_spec (origin w r) q

theorem size (q : valid r w) :
    (segment r w).length+1=w.length ∧ 2≤(segment r w).length ∧ (segment r w).length≤4 := by
  have t := (edgePerm q).map Prod.fst
  rw [firsts,firsts] at t
  have h := t.length_eq
  rw [opening,List.length_cons] at h
  obtain ⟨a,b,_⟩ := q
  omega

theorem lengthSum (u : ∀w∈A,valid r w) :
    ((A.map (segment r)).flatMap pairs).length + 2*(A.length:Int)=tot A (fun w => (w.length:Int)) := by
  induction A with
  | nil => rfl
  | cons w A ih =>
    rw [List.forall_mem_cons] at u
    have v := size u.1
    have t : (pairs (segment r w)).length+1=(segment r w).length := by
      generalize segment r w=x at *
      match x with
      | [_,_] | [_,_,_] | [_,_,_,_] => rfl
      | [] | [_] | _::_::_::_::_::_ => simp at v
    have := ih u.2
    rw [List.map_cons,List.flatMap_cons,List.length_append,List.length_cons,consTot]
    omega

theorem inside (q : valid r w) (h : i<r) (m : (i,(i+1)%r)∈edges w) :
    step r i∈pairs (segment r w) := by
  have t := (edgePerm q).subset m
  have e := size q
  have b := Nat.mod_lt (i+1) (show 0<r by omega)
  generalize segment r w=x at *
  match x with
  | [a,b] | [a,b,c] | [a,b,c,d] =>
    simp only [step,pairs,opening,edges,legs,List.mem_cons,List.not_mem_nil,Prod.mk.injEq] at t ⊢
    grind
  | [] | [_] | _::_::_::_::_::_ => simp at e

theorem exactArcs (nd : (circuit r).Nodup) (n : A.length=4) (u : ∀w∈A,valid r w)
    (v : tot A (fun w => (w.length:Int))=r+8)
    (l : ∀i,i<r → ∃w∈A,around w i ((i+1)%r)) :
    (circuit r).Perm ((A.map (segment r)).flatMap pairs) := by
  apply Quads83.eqLen nd
  · intro e h
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨w,j,t⟩ := l i (List.mem_range.mp m)
    exact List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem j,
      inside (u _ j) (List.mem_range.mp m) ((edgeIff _).mpr t)⟩
  rw [circuit,List.length_map,List.length_range]
  have := lengthSum u
  omega

theorem covered (nd : (circuit r).Nodup) (n : A.length=4) (u : ∀w∈A,valid r w)
    (v : tot A (fun w => (w.length:Int))=r+8)
    (l : ∀i,i<r → ∃w∈A,around w i ((i+1)%r)) :
    ∃B∈panels r,(A.map (fun w => opening r (segment r w))).Perm B := by
  have p := exactArcs nd n u v l
  have good0 : A.map (segment r)⊆menu r := by
    intro t m
    obtain ⟨w,j,rfl⟩ := List.mem_map.mp m
    apply menuOf (size (u _ j)).2
    exact fun _ h => p.symm.subset (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem j,h⟩)
  obtain ⟨_,m,e⟩ := fromData p nd good0 (by rw [List.length_map,n])
  have t := e.map (opening r)
  rw [List.map_map] at t
  exact ⟨_,List.mem_map_of_mem m,t⟩

theorem transfer {C : MapWords} (s : ∀w∈A,valid r w)
    (e : (A.map (fun w => opening r (segment r w))).Perm C)
    (p : equivalent r k C B π=true) : equivalent r k A B π=true := by
  have m (w) (t : w∈A) : fits π w=fits π (opening r (segment r w)) := by
    funext a
    apply Bool.eq_iff_iff.mpr
    have y := (edgePerm (s w t)).map (relabel π)
    simp only [fits,List.isPerm_iff]
    exact ⟨fun q => y.symm.trans q,fun q => y.trans q⟩
  have v (w) (t : w∈A) : image π B w=image π B (opening r (segment r w)) := by
    simp only [image,m w t]
  simp only [equivalent,Bool.and_eq_true,List.all_eq_true,List.isPerm_iff] at p ⊢
  refine ⟨⟨p.1.1,?_⟩,?_⟩
  · intro w h
    rw [v w h,m w h]
    exact p.1.2 _ (e.subset (List.mem_map_of_mem h))
  have q := (e.map (image π B)).trans p.2
  rw [List.map_map] at q
  have y : A.map (image π B)=A.map (image π B ∘ (fun w => opening r (segment r w))) :=
    List.map_congr_left v
  rw [y]
  exact q

#print axioms covered
#print axioms transfer
end Blocks84
