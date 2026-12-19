import Plus.Work69Zones
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Floor69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

/-- An internal gate on the horizontal connector can be found at
the first admissible x. This implication uses tight boxes. -/
theorem bridgeEast (r : Division (hex s) qs) (f : Wall (gate qs) v E w) :
    bridge qs v w E := by
  intro p m
  by_cases h : stopAt v E p
  · exact .inl h
  right
  apply Classical.byContradiction;intro j
  obtain ⟨z,l⟩ := witness (r.ok _ m) h
  have c := f.1
  apply f.2 (travel v E (delay p v E)) _ _ ⟨p,m,l⟩
  · by_cases y : delay p v E=0
    · left;rw [y];simp [travel]
    right
    exact ⟨rfl,by change v.x<v.x+delay p v E;omega⟩
  simp only [toward,delay,travel,stopAt,rev,V.z] at j c ⊢
  omega

theorem eastZones (r : Division (hex s) qs)
    (u : Deep (hex s) v) (t : Deep (hex s) w)
    (f : Wall (gate qs) v E w) (a : Arms (gate qs) v E)
    (b : Arms (gate qs) w W) : Zones s true qs (hZ v w) := by
  have k := bridgeEast r f
  have dir : v.y=w.y ∧ v.x<w.x := f.1
  constructor
  · intro p m i j x y
    have hp := r.ok p m
    have a1 := Arm05.runOfBeam r.ok a.1 p m
    have a2 := Arm05.runOfBeam r.ok a.2 p m
    have b1 := Arm05.runOfBeam r.ok b.1 p m
    have b2 := Arm05.runOfBeam r.ok b.2 p m
    have ab := k p m
    have opts : (p.b≤v.x ∧ p.f≤v.z) ∨ (w.x≤p.a ∧ w.z≤p.e) ∨
        (v.y≤p.c ∧ p.b≤w.x ∧ v.z≤p.e) ∨ (p.d≤v.y ∧ v.x≤p.a ∧ p.f≤w.z) := by
      simp only [Box.ok,stopAt,rev,nxt,V.z] at hp a1 a2 b1 b2 ab ⊢
      omega
    simp only [Box.has,hZ,V.z] at opts x y ⊢
    rcases opts with o|o|o|o <;> grind
  · exact ⟨_,(allGates u W).1,by simp only [hZ,A,V.z];grind⟩
  · exact ⟨_,(allGates t E).1,by simp only [hZ,A,V.z];grind⟩
  · exact ⟨_,(allGates u E).1,by simp only [hZ,A,V.z];grind⟩
  · exact ⟨_,(allGates u S).1,by simp only [hZ,A,V.z];grind⟩

end Floor69
