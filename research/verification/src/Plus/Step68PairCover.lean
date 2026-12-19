import Poly.Congruence
open Poly
namespace Twin68
set_option maxHeartbeats 1200000
variable {s : Int} {k i j a b n : Nat} {ps qs rs : List Box}
def represents (ps rs : List Box) := ∀ p∈ps, ∃ q∈rs, Cong p q

theorem trans (h : represents ps qs) (f : represents qs rs) : represents ps rs := by
  intro p x
  obtain ⟨q,y,c⟩ := h p x
  obtain ⟨r,z,d⟩ := f q y
  exact ⟨_,z,c.trans d⟩

theorem reduce (h : witness ps i j n=true) : represents ps (ps.eraseIdx j) := by
  unfold witness at h
  split at h
  · rename_i x y e f
    obtain ⟨lt,w⟩ := of_decide_eq_true h
    intro p m
    obtain ⟨l,hl⟩ := List.mem_iff_getElem?.mp m
    by_cases k : l=j
    · subst l
      have : p=y := by grind
      subst p
      exact ⟨x,List.mem_eraseIdx_iff_getElem?.mpr ⟨i,by omega,e⟩,(pair_sound w).symm⟩
    exact ⟨p,List.mem_eraseIdx_iff_getElem?.mpr ⟨_,k,hl⟩,.refl _⟩
  contradiction

/-- The two sides perpendicular in support coordinates to each of the
    three coordinate forms, in opposite pairs. Zero means a vertex. -/
def lengths (p : Box) : List Int :=
  [p.d+p.a-p.e,p.f-p.b-p.c,p.b+p.c-p.e,p.f-p.a-p.d,p.e-p.a-p.c,p.b+p.d-p.f]
def pent (p : Box) := ((lengths p).filter (0 < ·)).length == 5
def para (p : Box) :=
  decide (p.d+p.a-p.e=p.f-p.b-p.c ∧ p.b+p.c-p.e=p.f-p.a-p.d ∧
    p.e-p.a-p.c=p.b+p.d-p.f ∧ ((lengths p).filter (0 < ·)).length=4)
def types (ps : List Box) := (ps.filter pent).length=2 ∧ ps.all (fun p => pent p || para p)=true
instance (ps : List Box) : Decidable (types ps) := by unfold types;infer_instance

def exactClasses (ps : List Box) (n : Nat) :=
  ∃ rs, rs.Sublist ps ∧ rs.length=n ∧ represents ps rs ∧
    rs.Pairwise (fun x y => ¬Cong x y)

def realized (k : Nat) := ∃ (s : Int) (ps : List Box), 0<s ∧ ps.length=k ∧
  (∀ p∈ps, p.ok ∧ p.area*k=6*s*s) ∧ Covers (hex s) ps ∧ types ps ∧ exactClasses ps (k-2)

theorem fromRows (size : 0<s) (n : ps.length=k)
    (valid : ps.all (rowOK s k)=true) (bal : Balanced (hex s) ps)
    (w : witness ps i j 0=true) (z : witness (ps.eraseIdx j) a b 0=true)
    (different : (((ps.eraseIdx j).eraseIdx b).map Box.spectrum).Nodup)
    (kind : types ps) : realized k := by
  have h : ∀ p∈ps, p.ok ∧ p.area*k=6*s*s := by
    simpa [rowOK] using List.all_eq_true.mp valid
  have t {q : List Box} {u v : Nat} (f : witness q u v 0=true) :
      (q.eraseIdx v).length=q.length-1 := by
    unfold witness at f;split at f
    · rename_i x y e r
      obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp r
      exact List.length_eraseIdx_of_lt l
    contradiction
  refine ⟨s,ps,size,n,h,balanced_covers (by simp only [hex,Box.ok];omega)
    (fun p e => (h p e).1) bal,kind,_,(List.eraseIdx_sublist _ _).trans
      (List.eraseIdx_sublist _ _),?_,trans (reduce w) (reduce z),?_⟩
  · rw [t z,t w,n];omega
  exact (List.pairwise_map.mp different).imp (fun q c => q c.eqKey)
end Twin68
