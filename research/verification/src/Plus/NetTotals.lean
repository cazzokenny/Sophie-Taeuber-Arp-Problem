import Plus.NetDivide
open Poly hiding L R
open HalfNet HalfNet.D
namespace Net45
set_option maxHeartbeats 1700000
variable {p q h : Box} {v w : V} {d : D} {t u : Cell}

noncomputable def tag (P : Prop) : Int := by classical exact if P then 1 else 0
theorem yes {P} (h : P) : tag P = 1 := by simp [tag,h]
theorem no {P} (h : ¬P) : tag P = 0 := by simp [tag,h]
theorem tagSub {P Q} (h : Q → P) : tag P - tag Q = tag (P ∧ ¬Q) := by
  unfold tag;split <;> split <;> grind
theorem tagOr {P Q} (h : P → Q → False) : tag (P ∨ Q) = tag P + tag Q := by
  unfold tag;split <;> split <;> grind
variable {α β : Type} {l : List α} {f k : α → Int}

def tot (l : List α) (f : α → Int) : Int := (l.map f).sum

@[simp] theorem nilTot (f : α → Int) : tot [] f = 0 := rfl
@[simp] theorem consTot (a : α) (l : List α) (f : α → Int) :
    tot (a::l) f=f a + tot l f := by simp [tot]
theorem changeTot (h : ∀ x∈l, f x=k x) : tot l f=tot l k := by
  unfold tot;rw [List.map_congr_left h]
theorem addTot (l : List α) (f k : α → Int) :
    tot l (fun x => f x+k x) = tot l f+tot l k := by
  induction l <;> simp <;> omega
theorem subTot (l : List α) (f k : α → Int) :
    tot l (fun x => f x-k x) = tot l f-tot l k := by
  induction l <;> simp <;> omega
theorem oneTot (l : List α) : tot l (fun _ => 1) = l.length := by
  induction l <;> simp <;> omega
theorem zeroTot (l : List α) : tot l (fun _ => 0) = 0 := by induction l <;> simp_all
theorem swapTot (l : List α) (m : List β) (f : α → β → Int) :
    tot l (fun x => tot m (f x)) = tot m (fun y => tot l (fun x => f x y)) := by
  induction l <;> simp_all [zeroTot,addTot]
theorem minTot (h : ∀ x∈l, f x≤k x) : tot l f ≤ tot l k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    simpa using Int.add_le_add h.1 (ih h.2)
theorem once (n : l.Nodup) (P : α → Prop) (h : ∀ x∈l, ∀ y∈l,P x → P y → x=y) :
    tot l (fun x => tag (P x))=tag (∃ x∈l,P x) := by
  induction l with
  | nil => simp [tag]
  | cons a l ih =>
    rw [List.nodup_cons] at n
    simp only [List.forall_mem_cons] at h
    simp only [consTot,List.mem_cons,or_and_right,exists_or,exists_eq_left,ih n.2 (fun x m => (h.2 x m).2)]
    symm;apply tagOr;rintro p ⟨y,m,q⟩
    exact n.1 ((h.1.2 y m p q).symm ▸ m)
theorem delta (n : l.Nodup) (a : α) :
    tot l (fun x => tag (a=x))=tag (a∈l) := by
  rw [once n _ (by grind)]
  simp
theorem deltaSum {m : List β} (n : l.Nodup) (g : β → α) (h : ∀ x∈m,g x∈l) :
    tot l (fun v => tot m (fun x => tag (g x=v)))=m.length := by
  rw [swapTot,←oneTot]
  exact changeTot fun x t => (delta n _).trans (yes (h x t))
theorem support (l : List α) : ∃ s : List α,s.Nodup ∧ ∀x∈l,x∈s := by
  obtain ⟨s,n,h,_⟩ := finiteMap (as:=l) (r:=Eq) (fun a _ => ⟨a,rfl⟩)
  refine ⟨s,n,?_⟩
  intro x m;obtain ⟨_,i,rfl⟩ := h _ m;exact i

end Net45
