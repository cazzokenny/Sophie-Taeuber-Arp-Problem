import Plus.NetTotals
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

def low (q : Box) : V := ⟨q.a,q.e-q.a⟩
theorem bottom (a : q.ok) :
    low q=v ↔ (q.has (A v E) ∨ q.has (A v R)) ∧ ¬both q v N ∧ ¬both q v R := by
  cases v;simp only [low,V.mk.injEq,both,A,B,nxt,rev,Box.has,Box.ok] at *;omega

theorem sectorSum (a b c d : Prop) :
    tag ((b ∨ c) ∧ ¬(a ∧ b) ∧ ¬(c ∧ d)) =
    tag b + tag c - tag (a ∧ b) - tag (b ∧ c) - tag (c ∧ d) + tag (a ∧ b ∧ c ∧ d) := by
  by_cases u : a <;> by_cases v : b <;> by_cases w : c <;> by_cases x : d <;>
    simp [tag,u,v,w,x]

theorem birth (a : q.ok) (v : V) :
    tag (low q=v)=tag (q.has (A v E))+tag (q.has (A v R))
      - tag (both q v N) - tag (both q v E) - tag (both q v R) + tag (Deep q v) := by
  have t : Deep q v ↔ q.has (A v N) ∧ q.has (A v E) ∧ q.has (A v R) ∧ q.has (A v S) := by
    simp only [Deep,Box.has,A,V.z];omega
  rw [bottom a,t]
  exact sectorSum _ _ _ _

variable {ps : List Box}
theorem Division.cells (g : Division p ps) (t : Cell) :
    tot ps (fun q => tag (q.has t))=tag (p.has t) := by
  rw [once g.nodup _ (fun _ m _ n a b => g.one m n a b)]
  exact congrArg tag (propext ⟨fun ⟨_,m,h⟩ => below (g.sub m) h,g.get⟩)
theorem Division.gates (g : Division p ps) (v : V) (d : D) :
    tot ps (fun q => tag (both q v d))=tag (gate ps v d) :=
  once g.nodup _ (fun _ m _ n a b => g.one m n a.1 b.1)

theorem Division.center (g : Division p ps) :
    (∃q∈ps,Deep q v) ↔ ∀ d, gate ps v d := by
  constructor
  · rintro ⟨_,m,k⟩ d;exact ⟨_,m,allGates k d⟩
  intro h
  obtain ⟨q,m,a⟩ := h R
  obtain ⟨r,n,b⟩ := h E
  obtain ⟨s,o,c⟩ := h N
  have : q=r := g.one m n a.1 b.2
  subst r
  have : q=s := g.one m o b.1 c.2
  subst s
  exact ⟨_,m,deep3 (d:=R) a b c⟩

def cuts (p : Box) (ps : List Box) : Gates := fun v d => both p v d ∧ ¬gate ps v d
def active (p : Box) (F : Gates) (v : V) := Deep p v ∧ ∃ d,F v d
noncomputable def flux (p : Box) (F : Gates) (v : V) :=
  tag (F v N)+tag (F v E)+tag (F v R)-tag (active p F v)
theorem Division.loss (g : Division p ps) (v : V) :
    tag (Deep p v)-tot ps (fun q => tag (Deep q v))=tag (active p (cuts p ps) v) := by
  rw [once g.nodup _ (fun _ m _ n a b => g.one m n (allGates a E).1 (allGates b E).1),
    tagSub (by rintro ⟨q,m,f⟩;have := g.sub m;unfold Under at this;unfold Deep at *;omega),g.center]
  apply congrArg tag;apply propext
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k,by obtain ⟨d,j⟩ := Classical.not_forall.mp h;exact ⟨d,allGates k d,j⟩⟩
  rintro ⟨k,d,_,j⟩;exact ⟨k,fun f => j (f d)⟩

/-- Local Euler formula, valid also at coincident spoke endpoints. -/
theorem balance (g : Division p ps) (v : V) :
    tot ps (fun q => tag (low q=v)) = tag (low p=v) + flux p (cuts p ps) v := by
  rw [changeTot (l:=ps) (f:=fun q => tag (low q=v)) (fun q m => birth (g.ok q m) v),
    addTot,subTot,subTot,subTot,addTot,g.cells,g.cells,g.gates,g.gates,g.gates,birth g.valid]
  have y (d : D) : tag (both p v d)-tag (gate ps v d) = tag (cuts p ps v d) :=
    tagSub g.cap
  unfold flux
  rw [←y,←y,←y,←g.loss];omega

end Net45
