import Plus.ContactScale
open Poly
namespace ContactOrder
set_option maxHeartbeats 11000000
set_option maxRecDepth 16384

/-- Equality of sets of shapes, with reflections allowed. On the present
lists no shape is repeated. -/
def samePieces (t u : List Box) := (∀ p∈t,∃ q∈u,Cong p q) ∧ (∀ q∈u,∃ p∈t,Cong q p)

def tag (t : List Box) := (atBox t 7).spectrum
def tags : List Int := [795960,508104,464886]

private def embeds (t u : List Box) :=
  t.all fun p => u.any fun q => (List.range 12).any fun j => decide (pairOK p q j)

private theorem sound {t u : List Box} (h : embeds t u=true) :
    ∀ p∈t,∃ q∈u,Cong p q := by
  intro p k
  obtain ⟨q,m,v⟩ := List.any_eq_true.mp (List.all_eq_true.mp h p k)
  obtain ⟨j,_,w⟩ := List.any_eq_true.mp v
  exact ⟨q,m,pair_sound (of_decide_eq_true w)⟩

private def comparison (t u : List Box) :=
  if tag t=tag u then embeds t u else u.all fun p => decide (tag t≠p.spectrum)

theorem kits {t u : List Box} (m : t∈layouts) (n : u∈layouts) :
    samePieces t u ↔ tag t=tag u := by
  have c : layouts.all (fun a => layouts.all (comparison a))=true := by decide +kernel
  have h := List.all_eq_true.mp (List.all_eq_true.mp c t m) u n
  have g := List.all_eq_true.mp (List.all_eq_true.mp c u n) t m
  unfold comparison at h g
  by_cases v : tag t=tag u
  · rw [if_pos v] at h
    rw [if_pos v.symm] at g
    exact ⟨fun _ => v,fun _ => ⟨sound h,sound g⟩⟩
  rw [if_neg v] at h
  refine ⟨fun e => ?_,fun w => (v w).elim⟩
  have l := (layouts504.2.2 t m).count
  obtain ⟨q,r,z⟩ := e.1 (atBox t 7) (atMem (by omega))
  exact False.elim ((of_decide_eq_true (List.all_eq_true.mp h q r)) z.eqKey)

theorem threeKits :
    tags.Nodup ∧ tags.length=3 ∧ layouts.length=12 ∧
    (∀ t∈layouts,tag t∈tags) ∧
    (∀ j∈tags,(layouts.filter (fun t => tag t == j)).length=4) ∧
    (∀ t∈layouts,∀ u∈layouts,samePieces t u ↔ tag t=tag u) ∧
    layouts.Pairwise (fun a b => ¬SameLayout a b) := by
  exact ⟨by decide +kernel,by decide +kernel,twelve.1,by decide +kernel,by decide +kernel,
    fun _ m _ n => kits m n,inequivalent⟩

theorem kitScale {t u : List Box} {k : Int} (d : 0<k) :
    samePieces (t.map (stretch k)) (u.map (stretch k)) ↔ samePieces t u := by
  have T (a b : List Box) : (∀ p∈a.map (stretch k),∃ q∈b.map (stretch k),Cong p q) ↔
      (∀ p∈a,∃ q∈b,Cong p q) := by
    constructor
    · intro z p m
      obtain ⟨q,v,h⟩ := z _ (List.mem_map_of_mem m)
      obtain ⟨r,g,rfl⟩ := List.mem_map.mp v
      exact ⟨r,g,descends k d h⟩
    intro z p m
    obtain ⟨r,g,rfl⟩ := List.mem_map.mp m
    obtain ⟨q,j,h⟩ := z _ g
    exact ⟨_,List.mem_map_of_mem j,Screen.enlarge k h⟩
  exact and_congr (T t u) (T u t)

theorem layoutScale {t u : List Box} {k : Int} (d : 0<k) :
    SameLayout (t.map (stretch k)) (u.map (stretch k)) ↔ SameLayout t u := by
  refine ⟨?_,fun h => layoutStretch h k⟩
  rintro ⟨j,h,g⟩
  let f (p : Box) : Box := ⟨p.a/k,p.b/k,p.c/k,p.d/k,p.e/k,p.f/k⟩
  have left (p : Box) : f (stretch k p)=p := by
    cases p;simp [f,stretch,Int.mul_ediv_cancel _ (Int.ne_of_gt d)]
  have a (p : Box) : oriented (stretch k p) j=stretch k (oriented p j) := by
    unfold oriented;split
    · exact turnsStretch _ _ _
    exact turnsStretch (mirror p) _ _
  have v := g.map f
  simp only [List.map_map,Function.comp_def,a,left] at v
  change (t.map (fun p => oriented p j)).Perm (u.map id) at v
  rw [List.map_id] at v
  exact ⟨j,h,v⟩
end ContactOrder
