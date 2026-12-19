import Plus.Step68Incidence
namespace Chain68
set_option maxHeartbeats 1600000
variable {X C : Type}

structure System (X C : Type) where
  p : Nat
  hp : 6<p
  M : X → C → Int
  base : List C
  cols : List C
  w : C → Rat
  c : X → Int
  span : ∀ j, generated M p base j
  size : ∀ x j, -3≤M x j ∧ M x j≤3
  small : ∀ x, 0≤reading M x cols w c ∧ 2*reading M x cols w c<1

namespace System
variable (S : System X C)
def val (x : X) := reading S.M x S.cols S.w S.c
def has (f : C → Int) (x : X) :=
  ∃ b : Int, (b=1 ∨ b= -1) ∧ ∀ j∈S.base, S.M x j=b*f j

theorem agree {f : C → Int} {x y : X} (h : S.has f x) (k : S.has f y) :
    S.val x=S.val y := by
  obtain ⟨a,l,g⟩ := h;obtain ⟨b,t,m⟩ := k
  apply sameValue S.hp x y S.span S.size (a*b) _ _ S.cols S.w S.c S.small
  · rcases l with rfl|rfl <;> rcases t with rfl|rfl <;> decide
  intro j w
  rw [g j w,m j w]
  rcases t with rfl|rfl <;> grind

noncomputable def choose (f : C → Int) : Rat := by
  classical
  exact if h : ∃ x, S.has f x then S.val (Classical.choose h) else 0

theorem chooseNonneg (f : C → Int) : 0≤S.choose f := by
  unfold choose
  split
  · exact (S.small _).1
  exact Rat.le_refl

def matchesAt (fs : List (C → Int)) (u : Rat) := ∃ x, u=S.val x ∧ ∃ f∈fs, S.has f x
theorem represented {fs : List (C → Int)} {u : Rat} (h : S.matchesAt fs u) :
    u∈fs.map S.choose := by
  obtain ⟨x,rfl,f,j,k⟩ := h
  have e : ∃ x, S.has f x := ⟨x,k⟩
  exact List.mem_map.mpr ⟨_,j,by unfold choose;rw [dif_pos e];exact S.agree (Classical.choose_spec e) k⟩

def onTile (A : Rat) (flat : Bool) (fs : List (C → Int)) (s : Shape) :=
  s.valid A ∧ (flat=true → s.u=0) ∧ ∀ x∈[s.u,s.v,s.w], x=0 ∨ S.matchesAt fs x

theorem few {A : Rat} {flat : Bool} {fs : List (C → Int)} {t : List Shape}
    (h : ∀ s∈t, S.onTile A flat fs s) : limited (fs.length+1) A flat t := by
  let l := 0::fs.map S.choose
  refine ⟨l,List.mem_cons_self,?_,by simp [l],?_⟩
  · intro x e
    rcases List.mem_cons.mp e with rfl|e
    · exact Rat.le_refl
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp e;exact S.chooseNonneg _
  intro s m
  obtain ⟨p,e,w⟩ := h s m
  have x : ∀ i∈[s.u,s.v,s.w], i∈l := by
    intro i n
    exact List.mem_cons.mpr ((w i n).imp_right (fun y => S.represented y))
  exact ⟨p,x _ (by simp),x _ (by simp),x _ (by simp),e⟩
end System
abbrev Coeff := Int × Int
def solo : List Coeff := [(1,0),(2,0),(3,0)]
def both : List Coeff := [(1,1),(1,-1),(1,2),(1,-2),(2,1),(2,-1)]
def joined := solo ++ [(0,1),(0,2),(0,3)] ++ both

theorem directions {a b : Int} (h : a.natAbs+b.natAbs≤3) (e : a≠0 ∨ b≠0) :
    (a,b)∈joined ∨ (-a,-b)∈joined := by
  have f : a= -3 ∨ a= -2 ∨ a= -1 ∨ a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
  rcases f with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [joined,solo,both] <;> omega

theorem double {a b : Int} (h : a.natAbs+b.natAbs≤3) (x : a≠0) (y : b≠0) :
    (a,b)∈both ∨ (-a,-b)∈both := by
  have f : a= -2 ∨ a= -1 ∨ a=1 ∨ a=2 := by omega
  rcases f with rfl|rfl|rfl|rfl <;> simp [both] <;> omega

theorem single {a : Int} (h : a.natAbs≤3) (x : a≠0) :
    (a,0)∈solo ∨ (-a,0)∈solo := by simp [solo];omega
end Chain68
