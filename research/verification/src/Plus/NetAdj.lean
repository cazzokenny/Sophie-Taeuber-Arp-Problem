import Plus.NetComponents
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

variable {c : Graph} {s r : Edge} {x y z : V}
def Edge.ties (s : Edge) (x y : V) :=
  (s.a=x ∧ s.b=y) ∨ (s.a=y ∧ s.b=x)
theorem fromTie (a : s.ties x y) (m : s∈c.edges) : c.adj x y := by
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,s,m,.inl ⟨rfl,rfl,rfl⟩⟩
  exact ⟨_,s,m,.inr ⟨rfl,rfl,rfl⟩⟩
theorem noSelf (g : Placed p c) (x : V) : ¬c.adj x x := by
  rintro ⟨_,l⟩;exact away (g.points l) rfl
theorem tieRay (g : Placed p c) (m : s∈c.edges) (a : s.ties x y) :
    ∃d,toward x d y ∧ s.onRay x d := by
  have u := (g.ok _ m).2
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨_,u,.inl (.inl ⟨rfl,rfl⟩)⟩
  exact ⟨_,backward u,.inl (.inr ⟨rfl,rfl⟩)⟩
theorem singleTie (g : Placed p c) (m : s∈c.edges) (n : r∈c.edges)
    (a : s.ties x y) (b : r.ties x y) : s=r := by
  obtain ⟨d,h,k⟩ := tieRay g m a;obtain ⟨i,j,l⟩ := tieRay g n b
  have := sameDir h j;subst i;exact g.simple _ m _ n _ _ k l

theorem tiesSum (g : Placed p c) (x y : V) :
    tag (c.adj x y) = tot c.edges (fun s => tag (s.ties x y)) := by
  rw [once g.ne _ (fun _ m _ n => singleTie g m n)]
  apply congrArg tag;apply propext
  constructor
  · rintro ⟨_,s,m,h⟩;exact ⟨s,m,by unfold Edge.ties;grind⟩
  rintro ⟨_,m,h⟩;exact fromTie h m

theorem perEnd (g : Placed p c) (n : s∈c.edges) (x : V) :
    tot c.nodes (fun y => tag (s.ties x y)) =
      tag (s.a=x ∧ s.b∈c.nodes)+tag (s.b=x ∧ s.a∈c.nodes) := by
  have := away (g.ok _ n).2
  rw [once g.nv _ (by unfold Edge.ties;grind),←tagOr (by grind)]
  apply congrArg tag;apply propext;unfold Edge.ties;grind

noncomputable def Graph.num (c : Graph) (x : V) :=
  tot c.nodes (fun y => tag (c.adj x y))
theorem adjAt (g : Placed p c) (x : V) :
    c.num x=tot c.edges (fun s => tag (s.a=x ∧ s.b∈c.nodes)+tag (s.b=x ∧ s.a∈c.nodes)) := by
  rw [Graph.num,changeTot (fun y _ => tiesSum g x y),swapTot]
  exact changeTot (fun s m => perEnd g m x)
theorem doubleEnd (g : Placed p c) (s : Edge) :
    tot c.nodes (fun x => tag (s.a=x ∧ s.b∈c.nodes)+tag (s.b=x ∧ s.a∈c.nodes)) =
      tag (c.inner s)+tag (c.inner s) := by
  rw [addTot,once g.nv _ (by grind),once g.nv _ (by grind)]
  simp only [Graph.inner,←and_assoc]
  congr 1 <;> apply congrArg tag <;> apply propext <;> grind
theorem twiceInside (g : Placed p c) : tot c.nodes c.num=c.e+c.e := by
  rw [changeTot (fun x _ => adjAt g x),swapTot,changeTot (fun s _ => doubleEnd g s),addTot]
  rfl
theorem numBound (g : Placed p c) (x : V) : c.num x≤c.deg x := by
  rw [adjAt g,Graph.deg];apply minTot
  intro s _;unfold tag;grind

theorem noExtra (g : Placed p c) (h : c.num x=c.deg x) (l : c.link x d y) :
    y∈c.nodes := by
  apply Classical.byContradiction;intro t
  obtain ⟨s,m,k⟩ := l
  have a : tot c.edges (fun r => tag (r.a=x ∧ r.b∈c.nodes)+tag (r.b=x ∧ r.a∈c.nodes)+tag (s=r))
      ≤ c.deg x := by
    apply minTot;intro r _;unfold tag;grind
  rw [addTot,←adjAt g,delta g.ne,yes m] at a;omega

theorem sumPerm {α : Type} {l r : List α} (k : l.Perm r) (f : α → Int) : tot l f=tot r f :=
  by induction k <;> (try simp) <;> omega
theorem matrix (g : Placed p c) {l : List V} (k : c.nodes.Perm l) :
    tot l (fun x => tot l (fun y => tag (c.adj x y)))=c.e+c.e := by
  rw [←twiceInside g,sumPerm k]
  exact changeTot fun x _ => (sumPerm k _).symm

theorem mirrorTag (c : Graph) (x y : V) : tag (c.adj y x)=tag (c.adj x y) :=
  congrArg tag (propext ⟨Graph.mirror,Graph.mirror⟩)
theorem selfTag (g : Placed p c) (x : V) : tag (c.adj x x)=0 := no (noSelf g x)
theorem boundsTag (P : Prop) : 0≤tag P ∧ tag P≤1 := by unfold tag;split <;> decide
theorem ofTag {P : Prop} (a : tag P=1) : P := by unfold tag at a;grind

end Net45
