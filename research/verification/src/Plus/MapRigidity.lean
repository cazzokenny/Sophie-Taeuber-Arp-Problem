import Plus.EqualMixed
import Poly.Reality
open Std Lean.Grind Poly.Spectrum
namespace Mixed
set_option maxHeartbeats 1600000

structure Comparison (K : Type) where
  first : Six K
  second : Six K
  bound : Six K
  segments : Six (List K)

variable {K : Type} [Field K]
def Comparison.parts (z : Comparison K) : List (K × K) :=
  let a := z.segments
  let b := z.bound
  a.a.map (fun u => (u,b.a)) ++ a.b.map (fun u => (u,b.b)) ++
  a.c.map (fun u => (u,b.c)) ++ a.d.map (fun u => (u,b.d)) ++
  a.e.map (fun u => (u,b.e)) ++ a.f.map (fun u => (u,b.f))
def amounts (l : Six (List K)) : Six K :=
  ⟨total id l.a,total id l.b,total id l.c,total id l.d,total id l.e,total id l.f⟩
def pair (x : K × K) := [(x.1,x.2),(x.1,-x.2)]
def weight (x : K × K) := x.1*x.2
def value (z : Comparison K) := dot (C z.second) z.bound

theorem append {α : Type} (f : α → K) (a b : List α) :
    total f (a++b)=total f a+total f b := by
  induction a with
  | nil => simp only [List.nil_append,total];grind
  | cons x a ih => simp only [List.cons_append,total,ih];grind
theorem reorder {α : Type} (f : α → K) {xs ys : List α} (h : xs.Perm ys) :
    total f xs=total f ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [total,total,ih]
  | swap a b _ => simp only [total];grind
  | trans _ _ m k => exact m.trans k
theorem row (l : List K) (a : K) :
    total weight (l.map (fun u => (u,a)))=total id l*a := by
  induction l with
  | nil => simp only [List.map_nil,total];grind
  | cons x l ih =>
    rw [List.map_cons,total,total,ih];simp only [weight,id];grind

theorem balance {zs : List (Comparison K)} {outside : List K} {inside : List (K×K)}
    (h : ∀ z∈zs, amounts z.segments=C z.second)
    (e : (zs.flatMap Comparison.parts).Perm
      (outside.map (fun u => (u,1)) ++ inside.flatMap pair))
    (o : total id outside=6) : total value zs=6 := by
  have l : total weight (inside.flatMap pair)=0 := by
    clear e
    induction inside with
    | nil => rfl
    | cons a xs ih =>
      rw [List.flatMap_cons,append,ih]
      simp only [pair,total,weight];grind
  have v := reorder weight e
  rw [append,row,l,o] at v
  suffices q : total value zs=total weight (zs.flatMap Comparison.parts) by rw [q,v];grind
  clear e v
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.forall_mem_cons] at h
    rw [total,List.flatMap_cons,append,ih h.2]
    have a : value z=total weight z.parts := by
      unfold value;rw [←h.1]
      simp only [Comparison.parts,append,row,amounts,dot]
    rw [a]

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
def valid (T : K) (z : Comparison K) :=
  sides (C z.second) ∧ sides (C z.first) ∧ area z.second=T ∧ area z.first=T ∧
  below z.first z.bound ∧ amounts z.segments=C z.second

/-- The two support lists use the same normal ordering. The comparison
lengths come from the second drawing. Each internal side portion occurs
twice with opposite bounds from the first drawing. The first drawing
need not use the same outer corners as the second one. -/
theorem rigid {zs : List (Comparison K)} {outside : List K} {inside : List (K×K)}
    {T : K} (w : 0<T) (t : total (fun _ => T) zs=6)
    (h : ∀ z∈zs, valid T z)
    (e : (zs.flatMap Comparison.parts).Perm
      (outside.map (fun u => (u,1)) ++ inside.flatMap pair))
    (o : total id outside=6) :
    ∀ z∈zs, related z.second z.first 1 := by
  have a := balance (fun z m => (h z m).2.2.2.2.2) e o
  have b : ∀ z∈zs, T≤value z := by
    intro z m
    obtain ⟨u,v,l,r,g,_⟩ := h z m
    exact mixed u v (by grind) (by grind) g (by rw [l,r];grind)
  have d := sharp (fun _ => T) value zs b (by rw [a,t];grind)
  intro z m
  obtain ⟨u,v,l,r,g,_⟩ := h z m
  exact equalScale u v l r g w (d _ m)
#print axioms rigid
end Mixed
