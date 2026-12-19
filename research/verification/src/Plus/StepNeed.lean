import Plus.StepCuts
open Poly Peel
namespace Guill05
set_option maxHeartbeats 1600000
variable {p m n : Nat} {w r u s v : Rat} {c : Cell} {ts us : List Shape}

/-- Some parallel cut accounts for i+j leaves. Another leaf is needed
outside it. The cut need not be in the initial trapezoid. -/
def Need (p n : Nat) :=
  ∃ i j : Nat, 1≤i ∧ i≤2 ∧ 1≤j ∧ j≤2 ∧ 1+i+j≤n ∧ Gaps05.Gaps p i j

theorem Need.up (h : Need p m) (q : m≤n) : Need p n := by
  obtain ⟨i,j,a,b,c,d,u,v⟩ := h
  exact ⟨i,j,a,b,c,d,by omega,v⟩

def Outer (p : Nat) (w r : Rat) (ts : List Shape) :=
  (ts=[rect w r] ∧ p*w*r=3) ∨ Need p ts.length

def Tail (p : Nat) (u : Rat) (ts : List Shape) :=
  ((Shape.trap u∈ts) ∧ ts.length≤2 ∧
    (ts.length=2 → ∃ d : Rat, p*u*d=3 ∧ rect u d∈ts)) ∨ Need p (ts.length+1)

def Info (p : Nat) (ts : List Shape) : Cell → Prop
  | .box w r => Outer p w r ts
  | .trap u _ => Tail p u ts

theorem col (a : 0<r) (lp : 11≤p) (d : (ts++us).Nodup)
    (x : Outer p w r ts) (y : Outer p v r us) :
    Need p (ts++us).length := by
  rw [List.length_append]
  rcases x with ⟨rfl,h⟩|x
  · rcases y with ⟨rfl,k⟩|y
    · have q : w=v := canc (Rat.mul_pos (Rat.natCast_pos.mpr (show 0<p by omega)) a) (by grind)
      subst w;simp at d
    exact y.up (by omega)
  exact x.up (by omega)

theorem Outer.flip (x : Outer p w r ts) : Outer p r w ts := by
  rcases x with ⟨h,e⟩|x
  · exact .inl ⟨by rw [h,rect_symm],by grind⟩
  exact .inr x

theorem diag (a : 0<ts.length) (b : 0<us.length) (d : (ts++us).Nodup)
    (x : Tail p u ts) (y : Tail p u us) : Need p (ts++us).length := by
  rw [List.length_append]
  rcases x with ⟨x,_⟩|x
  · rcases y with ⟨y,_⟩|y
    · exact False.elim ((List.nodup_append.mp d).2.2 _ x _ y rfl)
    exact y.up (by omega)
  exact x.up (by omega)

theorem leg (lp : 11≤p) (l : 0<u) (n : 0<us.length) (d : (ts++us).Nodup)
    (x : Outer p u r ts) (y : Tail p u us) : Tail p u (ts++us) := by
  rcases x with ⟨rfl,h⟩|x
  · rcases y with ⟨f,q,b⟩|y
    · have m : us.length=1 := by
        by_cases t : us.length=2
        · obtain ⟨v,w,g⟩ := b t
          have e : r=v := canc (Rat.mul_pos (Rat.natCast_pos.mpr (show 0<p by omega)) l) (by grind)
          subst v
          exact False.elim ((List.nodup_append.mp d).2.2 _ List.mem_cons_self _ g rfl)
        omega
      exact .inl ⟨List.mem_append_right _ f,by simp [m],fun _ => ⟨r,h,by simp⟩⟩
    exact .inr (y.up (by simp))
  exact .inr (x.up (by rw [List.length_append];omega))

theorem base (lp : 11≤p) (a : 0<u) (b : 0<v) (l : v<r-u)
    (m : 0<ts.length) (n : 0<us.length)
    (w : p*(u*(2*r-u))=6*(ts.length:Rat))
    (k : p*(v*(2*(r-u)-v))=6*(us.length:Rat))
    (x : Tail p u ts) (y : Tail p v us) :
    Need p ((ts++us).length+1) := by
  rw [List.length_append]
  rcases x with ⟨_,e,_⟩|x
  · rcases y with ⟨_,f,_⟩|y
    · have adj : Gaps05.Adjacent p us.length ts.length 1 (r-u-v) (r-u) r :=
        ⟨by decide,by grind,by grind,by grind,by rw [Rat.intCast_natCast];grind,
          by rw [Rat.intCast_natCast];grind⟩
      exact ⟨us.length,ts.length,n,f,m,e,by omega,adj.gaps lp⟩
    exact y.up (by omega)
  exact x.up (by omega)

theorem Cut.info (hp : IsPrime p) (lp : 11≤p) (cut : Cut p c ts) (d : ts.Nodup) :
    Info p ts c := by
  induction cut with
  | box _ _ e => exact Or.inl ⟨rfl,e⟩
  | trap => exact Or.inl ⟨by simp,by simp,by simp⟩
  | tri e => exact False.elim (e.impossible hp lp)
  | col f g x y =>
    obtain ⟨a,b,_⟩ := List.nodup_append.mp d
    exact Or.inr (Guill05.col (f.measure hp lp).1.2 lp d (x a) (y b))
  | row f g x y =>
    obtain ⟨a,b,_⟩ := List.nodup_append.mp d
    exact Or.inr (Guill05.col (f.measure hp lp).1.1 lp d (Outer.flip (x a)) (Outer.flip (y b)))
  | diag _ f g x y =>
    obtain ⟨a,b,_⟩ := List.nodup_append.mp d
    exact Or.inr (Guill05.diag (f.measure hp lp).2.1 (g.measure hp lp).2.1 d (x a) (y b))
  | leg f g x y =>
    obtain ⟨a,b,_⟩ := List.nodup_append.mp d
    exact Guill05.leg lp (f.measure hp lp).1.1 (g.measure hp lp).2.1 d (x a) (y b)
  | bases f g x y =>
    obtain ⟨a,b,_⟩ := List.nodup_append.mp d
    obtain ⟨s,l,w⟩ := f.measure hp lp
    obtain ⟨t,q,r⟩ := g.measure hp lp
    exact Or.inr (base lp s.1 t.1 t.2 l q w r (x a) (y b))
end Guill05
