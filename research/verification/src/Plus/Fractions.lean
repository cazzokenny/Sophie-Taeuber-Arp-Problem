import Plus.Insert
open Poly Poly.Lengths Peel
namespace Exact
set_option maxHeartbeats 1800000
structure Reads (q : Fr) (x : Rat) : Prop where
  pos : 0<x
  den : 0<(q.2:Rat)
  eq : x*q.2=q.1

inductive Names : List Fr → List Rat → Prop
  | nil : Names [] []
  | cons {i j s t} : Reads i j → Names s t → Names (i::s) (j::t)

variable {N : Nat} {A x y : Rat} {q r : Fr} {s t : List Fr} {u v : List Rat}
theorem Reads.num (h : Reads q x) : 0<(q.1:Rat) := by rw [←h.eq];exact Rat.mul_pos h.pos h.den
theorem Reads.collision (h : Reads q x) (g : Reads r x) : ¬Unequal q r := by
  intro z;apply z
  apply Rat.natCast_inj.mp
  rw [Rat.natCast_mul,Rat.natCast_mul,←h.eq,←g.eq];grind
theorem Reads.mul (h : Reads q x) (g : Reads r y) :
    Reads (Lengths.mul q r) (x*y) := by
  refine ⟨Rat.mul_pos h.pos g.pos,?_,?_⟩
  · simp only [Lengths.mul,Rat.natCast_mul];exact Rat.mul_pos h.den g.den
  · simp only [Lengths.mul,Rat.natCast_mul,←h.eq,←g.eq];grind

theorem Reads.minLength (h : Reads q x) (a : A*N=3) (pn : 0<(N:Rat)) (pa : 0<A) :
    Reads (short N q) (min x (A/x)) := by
  have p := h.pos
  have w : 0<A/x := by rw [Rat.div_def];exact Rat.mul_pos pa (Rat.inv_pos.mpr p)
  have r : Reads (3*q.2,N*q.1) (A/x) := by
    refine ⟨w,?_,?_⟩
    · simp only [Rat.natCast_mul];exact Rat.mul_pos pn h.num
    · simp only [Rat.natCast_mul,Rat.natCast_ofNat,←h.eq]
      calc
        _ = (A/x*x)*N*q.2 := by grind
        _ = _ := by rw [Rat.div_mul_cancel (by grind),a]
  have e : lt (3*q.2,N*q.1) q=true ↔ A/x<x := by
    rw [lt,decide_eq_true_eq,←Rat.natCast_lt_natCast,Rat.natCast_mul,Rat.natCast_mul q.1]
    rw [←r.eq,←h.eq]
    constructor
    · intro l;apply small (Rat.mul_pos r.den h.den)
      grind
    · intro l
      have := Rat.mul_lt_mul_of_pos_right l (Rat.mul_pos r.den h.den)
      grind
  simp only [short,e]
  split
  · rw [show min x (A/x)=A/x by grind];exact r
  · rw [show min x (A/x)=x by grind];exact h

theorem Names.join (b : Names s u) (c : Names t v) : Names (s++t) (u++v) := by
  induction b with
  | nil => exact c
  | cons h _ ih => exact .cons h ih

theorem Names.length (b : Names s u) : u.length=s.length := by
  induction b with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Names.listed (b : Names s u) (h : x ∈ u) : ∃ q ∈ s, Reads q x := by
  induction b with
  | nil => simp at h
  | cons a _ ih =>
    rcases List.mem_cons.mp h with rfl | t
    · exact ⟨_,List.mem_cons_self,a⟩
    obtain ⟨q,hq,g⟩ := ih t
    exact ⟨q,List.mem_cons_of_mem _ hq,g⟩

theorem Names.bars (b : Names s u) (a : A*N=3) (pn : 0<(N:Rat)) (pa : 0<A)
    (h : (s.map (short N)).Pairwise Unequal) : (u.map (bar A)).Nodup := by
  induction b with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.pairwise_cons] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro t
    obtain ⟨v,hv,g⟩ := List.mem_map.mp t
    obtain ⟨r,hr,j⟩ := xs.listed hv
    have e := congrArg Prod.snd (congrArg Prod.snd g)
    have k := j.minLength a pn pa
    change min v (A/v)=_ at e
    rw [e] at k
    exact (x.minLength a pn pa).collision k (h.1 _ (List.mem_map_of_mem hr))
#print axioms Names.bars
end Exact
