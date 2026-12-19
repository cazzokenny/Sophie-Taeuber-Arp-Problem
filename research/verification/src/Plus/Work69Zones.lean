import Plus.Work69Location
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Floor69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

/-- Strip the unused nonsquare hypothesis from the four-zone count.
A coarse region can have square area without being triangular. -/
def Exact (s : Int) (F : Cell → Nat) (n : Nat) (p : Box) :=
  ∀t,p.has t ↔ (hex s).has t ∧ F t=n

variable {F : Cell → Nat} {a n : Nat}

theorem ownsSome (r : Division (hex s) qs) (u : existsAt s true F n) :
    ∃p∈qs,owns p F n := by
  obtain ⟨t,h,g⟩ := u
  obtain ⟨p,m,x⟩ := r.get h
  exact ⟨p,m,t,x,g⟩

theorem subsetSize {α : Type} [DecidableEq α] {l r : List α} (d : l.Nodup)
    (m : ∀x∈l,x∈r) : l.length≤r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h,k⟩ := List.nodup_cons.mp d
    have g := m a List.mem_cons_self
    have f : l.length≤(r.erase a).length := by
      apply ih k
      intro x t
      exact (List.mem_erase_of_ne (by rintro rfl;exact h t)).mpr
        (m x (List.mem_cons_of_mem _ t))
    have := List.length_erase_of_mem g
    have := List.length_pos_of_mem g
    simp;omega

theorem inFour {a b d e : Box} (l : qs.length≤4)
    (h : a∈qs) (j : b∈qs) (k : d∈qs) (t : e∈qs)
    (u : [a,b,d,e].Nodup) (m : p∈qs) : p=a ∨ p=b ∨ p=d ∨ p=e := by
  apply Classical.byContradiction
  intro no
  have f : [p,a,b,d,e].Nodup := List.nodup_cons.mpr ⟨by simpa using no,u⟩
  have y := subsetSize (r:=qs) f (by simp [h,j,k,t,m])
  simp at y;omega

theorem exactZone (r : Division (hex s) qs) (l : qs.length≤4)
    (u : Zones s true qs F) (h : existsAt s true F n) : ∃p∈qs,Exact s F n p := by
  obtain ⟨a,ma,ha⟩ := ownsSome r u.zero
  obtain ⟨b,mb,hb⟩ := ownsSome r u.one
  obtain ⟨d,md,hd⟩ := ownsSome r u.two
  obtain ⟨e,me,he⟩ := ownsSome r u.three
  have dis : [a,b,d,e].Nodup := by
    simp [differentZone u (by decide : 0≠1) ma ha hb,
      differentZone u (by decide : 0≠2) ma ha hd,
      differentZone u (by decide : 0≠3) ma ha he,
      differentZone u (by decide : 1≠2) mb hb hd,
      differentZone u (by decide : 1≠3) mb hb he,
      differentZone u (by decide : 2≠3) md hd he]
  have classify (p : Box) (w : p∈qs) (g : owns p F n) :
      (p=a ∧ n=0) ∨ (p=b ∧ n=1) ∨ (p=d ∧ n=2) ∨ (p=e ∧ n=3) := by
    have := inFour l ma mb md me dis w
    have := fun f : n≠0 => differentZone u f w g ha
    have := fun f : n≠1 => differentZone u f w g hb
    have := fun f : n≠2 => differentZone u f w g hd
    have := fun f : n≠3 => differentZone u f w g he
    grind
  obtain ⟨p,m,g⟩ := ownsSome r h
  refine ⟨p,m,fun t => ⟨?_,?_⟩⟩
  · intro i
    obtain ⟨x,j,k⟩ := g
    exact ⟨below (r.sub m) i,(u.same _ m _ _ i j).trans k⟩
  rintro ⟨y,w⟩
  obtain ⟨q,v,b'⟩ := r.get y
  have := classify _ v ⟨_,b',w⟩
  have := classify _ m g
  have eq : q=p := by grind
  exact eq ▸ b'

theorem Exact.diff (u : Exact s F a p) (t : Exact s F n q)
    (j : p.ok) (d : a≠n) : p≠q := by
  rintro rfl
  exact d (((u _).mp (pinned j)).2.symm.trans ((t _).mp (pinned j)).2)

end Floor69
