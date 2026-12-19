import Std
namespace Screen.Disk
set_option maxHeartbeats 1800000
abbrev Face := Nat × Nat × Nat
abbrev Faces := List Face

def rename (f : Nat → Nat) (t : Face) : Face := (f t.1,f t.2.1,f t.2.2)
def liftLeft (r j : Nat) (x : Nat) := if x≤j then x else r+x-j-1
def liftRight (r j h : Nat) (x : Nat) := if x<r-j then x+j else x+j+h
def join (r j h : Nat) (L R : Faces) :=
  (r-1,0,j)::((L.map (rename (liftLeft r j)))++R.map (rename (liftRight r j h)))
def free (r : Nat) (t : Faces) : Bool :=
  !t.any (fun a => [a.1,a.2.1,a.2.2].contains 0 && [a.1,a.2.1,a.2.2].contains (r-1))

/-- Boundary-root elimination certificates. The root face exposes an
interior vertex or splits the disk at a third boundary vertex. -/
inductive Peels : Nat → Nat → Faces → Prop where
  | edge : Peels 2 0 []
  | inner {r g : Nat} {t : Faces} (hr : 3≤r) (hg : 0<g)
      (p : Peels (r+1) (g-1) t) (q : free r t=true) :
      Peels r g ((r-1,0,r)::t)
  | split {r g j h : Nat} {l s : Faces} (a : 0<j) (b : j+1<r) (c : h≤g)
      (p : Peels (j+1) h l) (q : Peels (r-j) (g-h) s) :
      Peels r g (join r j h l s)

def base (r g : Nat) : List Faces := if r=2 ∧ g=0 then [[]] else []
def gen : Nat → Nat → Nat → List Faces
 | 0,r,g => base r g
 | d+1,r,g => base r g ++
   (if 3≤r ∧ 0<g then ((gen d (r+1) (g-1)).filter (free r)).map
      (fun t => (r-1,0,r)::t) else []) ++
   (List.range (r-2)).flatMap fun i =>
     let j := i+1
     (List.range (g+1)).flatMap fun h =>
       (gen d (j+1) h).flatMap fun l =>
         (gen d (r-j) (g-h)).map (join r j h l)

theorem baseOK {t : Faces} {r g : Nat} : t∈base r g ↔ r=2 ∧ g=0 ∧ t=[] := by
  unfold base;split <;> simp_all <;> grind

theorem step (d r g : Nat) (t : Faces) :
    t∈gen (d+1) r g ↔
    (r=2 ∧ g=0 ∧ t=[]) ∨
    (3≤r ∧ 0<g ∧ ∃ s∈gen d (r+1) (g-1), free r s=true ∧ (r-1,0,r)::s=t) ∨
    ∃ i, i<r-2 ∧ ∃ h, h<g+1 ∧ ∃ l∈gen d (i+1+1) h, ∃ s∈gen d (r-(i+1)) (g-h),
      join r (i+1) h l s=t := by
  rw [gen]
  split <;> simp only [List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range,
     List.mem_filter,baseOK,List.not_mem_nil] <;> grind

theorem sound {d r g : Nat} {t : Faces} (m : t∈gen d r g) : Peels r g t := by
  induction d generalizing r g t with
  | zero =>
    obtain ⟨rfl,rfl,rfl⟩ := baseOK.mp m
    exact .edge
  | succ d ih =>
    rcases (step d r g t).mp m with ⟨rfl,rfl,rfl⟩|⟨a,b,s,y,z,rfl⟩|⟨i,h,j,k,l,v,s,w,rfl⟩
    · exact .edge
    · exact .inner a b (ih y) z
    · exact .split (by omega) (by omega) (by omega) (ih v) (ih w)

theorem generates {r g d : Nat} {t : Faces} (p : Peels r g t)
    (fuel : r+2*g≤d+2) : t∈gen d r g := by
  induction p generalizing d with
  | edge =>
    cases d with
    | zero => simp [gen,base]
    | succ d => exact (step d _ _ _).mpr (.inl ⟨rfl,rfl,rfl⟩)
  | @inner r g t a b _ q ih =>
    cases d with
    | zero => omega
    | succ d => exact (step d _ _ _).mpr (.inr (.inl ⟨a,b,t,ih (by omega),q,rfl⟩))
  | @split r g j h l s a b c _ _ ih1 ih2 =>
    cases d with
    | zero => omega
    | succ d =>
      apply (step d _ _ _).mpr
      refine .inr (.inr ⟨j-1,by omega,h,by omega,l,?_,s,?_,?_⟩)
      all_goals rw [show j-1+1=j by omega]
      · apply ih1;omega
      · apply ih2;omega

theorem enumerate {r g : Nat} {t : Faces} :
    t∈gen (r+2*g-2) r g ↔ Peels r g t :=
  ⟨sound,fun p => generates p (by omega)⟩
#print axioms enumerate
end Screen.Disk
