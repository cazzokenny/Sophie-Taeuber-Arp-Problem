import ProjectChart
open Linear78 Search74 System75 Rebuild77
namespace Chart99
set_option maxHeartbeats 2200000
variable {s : Int} {r k : Nat} {P : Positions} {d : MapData} {v : Nat → Int}

/-- One linear certificate for a sign, or an outright contradiction
when the target is zero. The input proof uses original table indices. -/
structure Bound where
  p : Proof
  w : Nat
  deriving Repr

def force (X : Table) (r k : Nat) (d : MapData) (t : Form) (b : Bound) :=
 match combine r k X (sites X) b.p with
 | none => false
 | some a => bad 0 ⟨sub (pull (matrix d) a.f) (times b.w t),a.slack⟩

def assumes (X : Table) (r k : Nat) (d : MapData) (b : Bound) :=
  force X r k d (fixed 0) b

structure Context (s : Int) (r k : Nat) (P : Positions) (d : MapData) : Prop where
  positive : 0<s
  good : Ready s r k P
  coordsOk : valid (P.map Prod.fst) d=true
  areas : pieceTest s k (rebuild s k P)=true

theorem sign (cfg : Context s r k P d) {b : Bound} {f : Form}
    (h : force (P.map Prod.fst) r k d f b=true) :
    0<eval s (free s P d) f := by
  unfold force at h
  split at h
  · contradiction
  rename_i l e
  have u := safeSum cfg.positive cfg.good e
  have i := freeInside cfg.positive cfg.good.1 d
  apply Classical.byContradiction
  intro w
  apply impossible ⟨cfg.positive,Or.inl rfl⟩ i _ h
  have v := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg b.w)
      (show eval s (free s P d) f≤0 by omega)
  unfold Holds at *
  simp only [valSub,valTimes,exactForm cfg.good.1 cfg.coordsOk]
  omega

theorem eliminates (cfg : Context s r k P d) {b : Bound}
    (h : assumes (P.map Prod.fst) r k d b=true) : False := by
  have w := sign cfg (f:=fixed 0) (b:=b) h
  simp at w

abbrev Ray := Nat × Int
def project (d : MapData) (j : Ray) := pull (matrix d) (normal j.1 j.2)

def strict (d : MapData) (X : Table) : List Form :=
 let S := sites X
 let inside := (List.range X.length).flatMap fun j =>
   axes.map fun a => pull (matrix d) (sub (fixed 1) (normal j a))
 let edges := d.links.filterMap fun e =>
   (pair S e.1 e.2 (fun x y => ⟨seg x y,1⟩)).map fun a => pull (matrix d) a.f
 fixed 1 :: (inside ++ edges)

def weak (d : MapData) (X : Table) (r : Nat) : List Form :=
  (List.range r).map fun i => pull (matrix d) (arc r X (sites X) i)

def HoldsAll (s : Int) (v : Nat → Int) (L : List Form) := ∀f∈L,0≤eval s v f

theorem strictValid (cfg : Context s r k P d) :
    ∀f∈strict d (P.map Prod.fst),0<eval s (free s P d) f := by
  intro f m
  simp only [strict,List.mem_cons,List.mem_append,List.mem_flatMap,
    List.mem_map,List.mem_range,List.mem_filterMap] at m
  rcases m with rfl|⟨i,t,a,g,rfl⟩|⟨j,_,l⟩
  · simpa using cfg.positive
  · rw [exactForm cfg.good.1 cfg.coordsOk]
    exact capValid cfg.good.1 t g
  obtain ⟨y,p,rfl⟩ := Option.map_eq_some_iff.mp l
  obtain ⟨a,b,e,u,m,rfl⟩ := pairResult p
  rw [exactForm cfg.good.1 cfg.coordsOk]
  exact (segmentValid cfg.good.1 e u m).1

theorem seeds (cfg : Context s r k P d) :
    HoldsAll s (free s P d) (strict d (P.map Prod.fst) ++ weak d (P.map Prod.fst) r) := by
  intro f m
  rcases List.mem_append.mp m with h|h
  · have := strictValid cfg _ h;omega
  obtain ⟨j,u,rfl⟩ := List.mem_map.mp h
  rw [exactForm cfg.good.1 cfg.coordsOk]
  exact arcValid cfg.good.1 (List.mem_range.mp u)

#print axioms sign
#print axioms seeds
end Chart99
