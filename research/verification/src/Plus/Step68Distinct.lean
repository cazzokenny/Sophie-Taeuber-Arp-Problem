import Std
namespace Count68
set_option maxHeartbeats 1100000
variable {T U V : Type}
variable [BEq T] [LawfulBEq T] {l k : List T} {a : T}

def card (l : List T) := l.eraseDups.length
def loss (l : List T) := l.length-card l

theorem unique (l : List T) :
    l.eraseDups.Nodup ∧ (∀ i, i∈l.eraseDups ↔ i∈l) ∧ l.eraseDups.Sublist l := by
  match l with
  | [] => exact ⟨by simp,by simp,.refl _⟩
  | a::k =>
    let f := fun i => !(i == a)
    have small : (k.filter f).length<(a::k).length := Nat.lt_succ_of_le (List.length_filter_le _ _)
    obtain ⟨d,e,t⟩ := unique (k.filter f)
    rw [List.eraseDups_cons]
    refine ⟨List.nodup_cons.mpr ⟨?_,d⟩,?_,List.Sublist.cons₂ _ (t.trans List.filter_sublist)⟩
    · change ¬a∈(k.filter f).eraseDups
      rw [e];simp [f]
    intro i
    change i∈a::(k.filter f).eraseDups ↔ _
    rw [List.mem_cons,e,List.mem_filter,List.mem_cons]
    simp [f];grind
termination_by l.length

theorem bound (l : List T) : card l≤l.length := (unique l).2.2.length_le

theorem sub {l k : List T} (p : l.Nodup) (q : ∀ i∈l, i∈k) : l.length≤k.length := by
  induction l generalizing k with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    rw [List.nodup_cons] at p;rw [List.forall_mem_cons] at q
    have z : l.length≤(k.erase i).length := ih p.2 (by
      intro j m
      have d : j≠i := by grind
      exact (List.mem_erase_of_ne d).mpr (q.2 j m))
    have s := List.length_erase_of_mem q.1
    have u : k≠[] := by intro e;subst k;simp at q
    have : 0<k.length := by cases k <;> simp_all
    rw [List.length_cons];omega

theorem iffLen : card l=l.length ↔ l.Nodup := by
  constructor
  · intro e
    have k := (unique l).2.2.eq_of_length e
    exact k ▸ (unique l).1
  intro d;exact Nat.le_antisymm (bound l) (sub d (fun i m => ((unique l).2.1 i).mpr m))

theorem incl (p : ∀ i∈l, i∈k) : card l≤card k :=
  sub (unique l).1 fun i m => ((unique k).2.1 i).mpr (p i (((unique l).2.1 i).mp m))

theorem cons (a : T) (l : List T) : card (a::l)=card l+(if a∈l then 0 else 1) := by
  by_cases m : a∈l
  · rw [if_pos m,Nat.add_zero]
    exact Nat.le_antisymm (incl (by intro i n;rcases List.mem_cons.mp n with rfl|n <;> assumption))
      (incl (fun i n => List.mem_cons_of_mem _ n))
  have h : (l.filter fun i => !(i==a))=l :=
    List.filter_eq_self.mpr (by intro i b;have : i≠a := (by grind);simp [this])
  unfold card;rw [if_neg m,List.eraseDups_cons,h,List.length_cons]

theorem shrink (h : k.Sublist l) : loss k≤loss l := by
  induction h with
  | slnil => exact Nat.le_refl _
  | @cons l k a h ih =>
    unfold loss at *
    rw [cons,List.length_cons]
    split <;> omega
  | @cons₂ l k a h ih =>
    unfold loss at *
    rw [cons,cons,List.length_cons,List.length_cons]
    have : a∈l → a∈k := fun m => h.subset m
    have p := bound l;have q := bound k
    split <;> split <;> first | omega | grind

variable [BEq U] [LawfulBEq U] {s : List V} {f : V → T} {g : V → U}
theorem invariant (h : ∀ a∈s, ∀ b∈s, f a=f b ↔ g a=g b) :
    card (s.map f)=card (s.map g) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [List.forall_mem_cons] at h
    have e : f i∈s.map f ↔ g i∈s.map g := by
      simp only [List.mem_map]
      constructor
      · rintro ⟨x,m,k⟩;exact ⟨x,m,((h.1 x (by simp [m])).mp k.symm).symm⟩
      rintro ⟨x,m,k⟩;exact ⟨x,m,((h.1 x (by simp [m])).mpr k.symm).symm⟩
    rw [List.map_cons,List.map_cons,cons,cons,ih (fun a m b n => h.2 a m b (by simp [n]))]
    split <;> split <;> grind
end Count68
