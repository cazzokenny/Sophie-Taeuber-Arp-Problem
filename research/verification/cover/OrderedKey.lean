import CyclicKey

open Search74 Polygon72
namespace Canon92
set_option maxHeartbeats 2200000
variable {A B : MapWords} {f g : Nat → Nat} {u v : Word}

def cmp (a b : Word) := decide (a ≤ b)
def arrange (A : MapWords) := A.mergeSort cmp
def act (f : Nat → Nat) (u : Word) := spin (u.map f)
def form (f : Nat → Nat) (A : MapWords) := arrange (A.map (act f))

theorem arranged (A : MapWords) : (arrange A).Perm A := List.mergeSort_perm _ _
theorem sorted (A : MapWords) : List.Pairwise (fun a b => a ≤ b) (arrange A) := by
  have t : ∀a b c, cmp a b=true → cmp b c=true → cmp a c=true := by
    simp only [cmp,decide_eq_true_eq]
    exact fun _ _ _ => List.le_trans
  have h : ∀a b,(cmp a b || cmp b a)=true := by
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
    exact List.le_total
  simpa only [cmp,decide_eq_true_eq] using List.pairwise_mergeSort t h A

theorem uniqueSort (t : A.Perm B) : arrange A=arrange B :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => List.le_antisymm) (sorted _) (sorted _)
    ((arranged _).trans (t.trans (arranged _).symm))

theorem sameForm (f : Nat → Nat) (t : A.Perm B) : form f A=form f B :=
  uniqueSort (t.map (act f))

theorem formCongr (t : ∀w∈A,∀i∈w,f i=g i) : form f A=form g A := by
  unfold form
  rw [List.map_congr_left (l:=A) (f:=act f) (g:=act g) (fun w i => by
    rw [act,act,List.map_congr_left (t w i)])]

theorem formLength (f : Nat → Nat) (A : MapWords) : (form f A).length=A.length :=
  (arranged _).length_eq.trans (List.length_map _)

theorem actTwice (f g : Nat → Nat) (w : Word) : act f (act g w)=act (f ∘ g) w := by
  unfold act
  have t := spinEq ((turnSpin (w.map g)).map f)
  rw [List.map_map] at t
  exact t.symm

theorem twice (f g : Nat → Nat) (A : MapWords) : form f (form g A)=form (f ∘ g) A := by
  change form f (arrange (A.map (act g)))=_
  rw [sameForm f (arranged (A.map (act g)))]
  simp only [form,List.map_map]
  rw [show act f ∘ act g=act (f ∘ g) from funext (actTwice _ _)]

def Bounded (k : Nat) (A : MapWords) := ∀w∈A,∀i∈w,i<k

theorem boundedForm {k : Nat} (a : Bounded k A) (p : ∀i, i<k → f i<k) : Bounded k (form f A) := by
  intro u i j y
  obtain ⟨w,m,e⟩ := List.mem_map.mp ((arranged _).subset i)
  subst u
  obtain ⟨b,c,r,s⟩ := turnSpin (w.map f)
  have q : j∈w.map f := by
    unfold act at y
    rw [s,List.mem_append] at y
    rw [r,List.mem_append]
    exact y.symm
  obtain ⟨t,b,rfl⟩ := List.mem_map.mp q
  exact p _ (a w m t b)

#print axioms twice
end Canon92
