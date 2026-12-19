import OrbitDomain

open Screen.Disk Disk71 Polygon72
namespace Canon92
set_option maxHeartbeats 2400000
variable {k r n j g : Nat} {F : Faces} {w : Word} {t : Face} {A : MapWords}

def below (k : Nat) (t : Face) := t.1<k ∧ t.2.1<k ∧ t.2.2<k
def limits (k : Nat) (F : Faces) := ∀t∈F,below k t

theorem relabelFace {h : Nat → Nat} {l : Nat} (p : below k t)
    (b : ∀i, i<k → h i<l) : below l (rename h t) :=
  ⟨b _ p.1,b _ p.2.1,b _ p.2.2⟩

theorem peelBounds (p : Peels r g F) : limits (r+g) F := by
  induction p with
  | edge => intro _ e;contradiction
  | @inner r g t hr hg _ _ ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl|h
    · simp only [below];omega
    rw [show r+g=r+1+(g-1) by omega]
    exact ih x h
  | @split r g j h l s a b d _ _ u v =>
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · simp only [below];omega
    rcases List.mem_append.mp m with m|m
    · obtain ⟨e,i,rfl⟩ := List.mem_map.mp m
      exact relabelFace (u _ i) (fun _ _ => by unfold liftLeft;split <;> omega)
    obtain ⟨e,i,rfl⟩ := List.mem_map.mp m
    exact relabelFace (v _ i) (fun _ _ => by unfold liftRight;split <;> omega)

theorem turnBounds (h : limits k F) : limits k (F.flatMap rotations) := by
  intro t u
  obtain ⟨z,m,l⟩ := List.mem_flatMap.mp u
  have b := h z m
  simp only [rotations,List.mem_cons,List.not_mem_nil,or_false] at l
  rcases l with rfl|rfl|rfl <;> unfold below at * <;> exact by grind

theorem reached {a b : Nat} (h : limits k F) (z : b<k) :
    Bounded k (reach F n a b) := by
  induction n generalizing b with
  | zero =>
    intro u m i t
    simp only [reach,List.mem_singleton] at m
    subst u; simpa using (List.mem_singleton.mp t).symm ▸ z
  | succ n ih =>
    intro u m i e
    rw [reach] at m
    rcases List.mem_append.mp m with m|m
    · obtain rfl := List.mem_singleton.mp m
      obtain rfl := List.mem_singleton.mp e
      exact z
    obtain ⟨v,j,y⟩ := List.mem_flatMap.mp m
    split at y
    · obtain ⟨l,r,rfl⟩ := List.mem_map.mp y
      rcases List.mem_cons.mp e with rfl|e
      · exact z
      exact ih (h _ j).2.2 _ r i e
    contradiction

theorem menuBounds (h : limits k F) : Bounded k (options F) := by
  intro w m i j
  rcases List.mem_append.mp m with m|m
  · obtain ⟨v,l,rfl⟩ := List.mem_map.mp m
    have e := (keyContains v i).mp j
    have p := h _ l
    simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl
    · exact p.1
    · exact p.2.1
    exact p.2.2
  obtain ⟨v,l,e⟩ := List.mem_flatMap.mp (List.mem_filter.mp m).1
  obtain ⟨a,z,rfl⟩ := List.mem_map.mp e
  have p := turnBounds h _ l
  rcases List.mem_cons.mp j with rfl|j
  · exact p.1
  rcases List.mem_cons.mp j with rfl|j
  · exact p.2.1
  exact reached (turnBounds h) p.2.2 _ z i j

theorem selected {L T : MapWords} (u : Bounded k L) (h : Bounded k T)
    (e : A∈cover r k L n F T) : Bounded k A := by
  induction n generalizing F T with
  | zero =>
    cases F with
    | nil => rw [cover] at e;split at e <;> simp_all
    | cons t v => contradiction
  | succ n ih =>
    cases F with
    | nil => rw [cover] at e;split at e <;> simp_all
    | cons t v =>
      rw [cover] at e
      split at e
      · obtain ⟨x,i,a⟩ := List.mem_flatMap.mp e
        split at a
        · refine ih ?_ a
          intro w m
          rcases List.mem_cons.mp m with rfl|m
          · exact u _ i
          exact h w m
        contradiction
      contradiction

theorem candidateBounds (b : r≤k) (e : A∈candidates r k) : Bounded k A := by
  obtain ⟨F,m,h⟩ := List.mem_flatMap.mp e
  have p := peelBounds (Screen.Disk.sound (List.mem_filter.mp m).1)
  rw [show r+(k-r)=k by omega] at p
  exact selected (menuBounds p) (by intro _ v;contradiction) h

theorem sourceBounds (b : r≤k) (e : A∈Slice91.active r k) : Bounded k A :=
  candidateBounds b (List.mem_filter.mp (List.mem_filter.mp e).1).1

theorem domainBounds (b : r≤k) (e : A∈domain r k) : Bounded k A := by
  obtain ⟨a,m,rfl⟩ := domainIff.mp e
  exact keyBound b (sourceBounds b m)

#print axioms candidateBounds
#print axioms domainBounds
end Canon92
