import Plus.Transfer73
open Poly Peel
namespace Exact
theorem subsetBound {xs ys : List Key} (u : xs.Nodup) (e : ∀ a ∈ xs, a∈ys) :
    xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have h := e x List.mem_cons_self
    obtain ⟨v,w,rfl⟩ := List.append_of_mem h
    have z := List.nodup_cons.mp u
    have cut : ∀ a∈xs, a∈v++w := by
      intro a ha
      have g := e a (List.mem_cons_of_mem _ ha)
      have ne : a≠x := by intro eq;subst a;exact z.1 ha
      simpa [ne] using g
    have := ih z.2 cut
    simp only [List.length_cons,List.length_append] at *
    omega

/-- Exactly the information from the two arms that the upper bound uses.
The third part has completely arbitrary shape keys. -/
def Restricted (s : Int) (n : Nat) (ps : List Box) :=
  Edge.EqualGrid s n ps ∧ ∃ (A w : Rat) (xs ys zs : List Key),
    Tree A 1 w xs ∧ Tree A 1 w ys ∧
    2≤xs.length ∧ 2≤ys.length ∧ (ps.map (key s)).Perm (zs++(xs++ys))

def DistinctSelection (s : Int) (ps : List Box) (ts : List Key) :=
  ts.Nodup ∧ ∀ a∈ts, a∈ps.map (key s)

theorem upper {s n ps ts} (h : Restricted s n ps) (v : DistinctSelection s ps ts) :
    ts.length+2≤n := by
  obtain ⟨g,A,w,xs,ys,zs,a,b,l,r,p⟩ := h
  obtain ⟨u,k,f⟩ := twoLosses a b l r zs
  have w1 := subsetBound (ys:=u) v.1 (fun a ha => (f a).mp (p.mem_iff.mp (v.2 a ha)))
  have w2 := p.length_eq
  rw [List.length_map,g.count] at w2
  omega

theorem sharp (p : Nat) (hp : IsPrime p) (lo : 11≤p) :
    (∀ s ps ts, Restricted s p ps → DistinctSelection s ps ts → ts.length+2≤p) ∧
    ∃ s ps ts, Restricted s p ps ∧ DistinctSelection s ps ts ∧ ts.length+2=p ∧
      TwoPairs s p ps ∧ ∃ d : Data p (p/3) (p%3), d.panels s ps := by
  refine ⟨fun _ _ _ => upper,?_⟩
  let d := Data.init (N:=p) (m:=p/3) (r:=p%3) (by omega)
    (by have := hp.2 3 (by omega) (by omega);omega) lo
  obtain ⟨s,ps,x,y⟩ := d.witness (by have := hp.2 2 (by omega) (by omega);omega)
  obtain ⟨a,b,ts,_,_,_,nd,l,v⟩ := x.2.2
  refine ⟨s,ps,ts,?_,⟨nd,fun i hi => v.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))⟩,
    l,x,d,y⟩
  obtain ⟨_,front,_,_,_,u,v,la,lb,_,_,pa⟩ := y
  exact ⟨x.1,_,_,_,_,front,u,v,by omega,by omega,List.Perm.of_eq pa⟩
#print axioms sharp
end Exact
