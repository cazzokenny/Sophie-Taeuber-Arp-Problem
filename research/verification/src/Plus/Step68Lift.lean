import Plus.Step68Marks
namespace Chain68
set_option maxHeartbeats 1800000
variable {X C : Type} {p : Nat} {a b : Int}

/-- A column is an integral combination of the chosen columns modulo p. -/
def generated (M : X → C → Int) (p : Nat) (base : List C) (j : C) :=
  ∃ w : C → Int, ∀ x, (p:Int) ∣ M x j-(base.map fun i => w i*M x i).sum

theorem lift (hp : 6<p) (e : (p:Int)∣a-b) (l : -3≤a ∧ a≤3) (r : -3≤b ∧ b≤3) :
    a=b := by
  by_cases h : a=b
  · exact h
  have g := Int.natAbs_dvd_natAbs.mpr e
  rw [Int.natAbs_natCast] at g
  have k := Nat.le_of_dvd (by omega) g;omega

theorem identify {M : X → C → Int} {base : List C} (hp : 6<p) (x y : X)
    (d : ∀ j, generated M p base j) (l : ∀ z j, -3≤M z j ∧ M z j≤3)
    (s : Int) (h : s=1 ∨ s= -1) (e : ∀ j∈base, M x j=s*M y j) :
    ∀ j, M x j=s*M y j := by
  intro j
  obtain ⟨w,f⟩ := d j
  have m : ∀ t : List C, t.Sublist base →
      (t.map (fun i => w i*M x i)).sum=s*(t.map (fun i => w i*M y i)).sum := by
    intro t
    induction t with
    | nil => simp
    | cons i t ih =>
      intro g
      have a := e _ (g.subset List.mem_cons_self)
      have k := ih ((List.Sublist.cons i (List.Sublist.refl t)).trans g)
      simp only [List.map_cons,List.sum_cons,a,k];grind
  have v := Int.dvd_sub (f x) (show (p:Int)∣s*(M y j-(base.map fun i => w i*M y i).sum) from Int.dvd_mul_of_dvd_right (f y))
  rw [m base (.refl _)] at v
  have t := l y j
  rw [show M x j-s*(base.map (fun i => w i*M y i)).sum-
      s*(M y j-(base.map fun i => w i*M y i).sum)=M x j-s*M y j by grind] at v
  exact lift hp v (l _ _) (by rcases h with rfl|rfl <;> grind)

theorem constantGap {u v : Rat} {s z : Int} (hu : 0≤u ∧ 2*u<1) (hv : 0≤v ∧ 2*v<1)
    (sgn : s=1 ∨ s= -1) (e : u-s*v=z) : u=v := by
  have h : (-1:Rat)<(z:Rat) ∧ (z:Rat)<1 := by
    rcases sgn with rfl|rfl <;> simp at e <;> grind
  have a : (-1:Int)<z ∧ z<1 := by
    constructor <;> apply Rat.intCast_lt_intCast.mp <;> simp <;> grind
  have b : z=0 := by omega
  rcases sgn with rfl|rfl <;> rw [b] at e <;> simp at e <;> grind

def reading (M : X → C → Int) (x : X) (cols : List C) (w : C → Rat) (c : X → Int) :=
  (c x:Rat)+(cols.map fun j => (M x j:Rat)*w j).sum

theorem sameValue {M : X → C → Int} {base : List C} (hp : 6<p) (x y : X)
    (d : ∀ j, generated M p base j) (l : ∀ z j, -3≤M z j ∧ M z j≤3)
    (s : Int) (h : s=1 ∨ s= -1) (e : ∀ j∈base, M x j=s*M y j)
    (cols : List C) (w : C → Rat) (c : X → Int)
    (sm : ∀ z, 0≤reading M z cols w c ∧ 2*reading M z cols w c<1) :
    reading M x cols w c=reading M y cols w c := by
  have r := identify hp x y d l s h e
  have f : ∀ t : List C, (t.map (fun j => (M x j:Rat)*w j)).sum=
      (s:Rat)*(t.map (fun j => (M y j:Rat)*w j)).sum := by
    intro t
    induction t with
    | nil => simp
    | cons j t ih =>
      simp only [List.map_cons,List.sum_cons,r j,Rat.intCast_mul,ih];grind
  apply constantGap (z:=c x-s*c y) (sm _) (sm _) h
  unfold reading
  rw [f,Rat.intCast_sub,Rat.intCast_mul];grind
end Chain68
