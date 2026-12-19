import Plus.MateArms
open Poly Poly.Edge Fork Rail20 Path20
open Contact hiding low Point corner cost
open Two20 hiding high
open Cut20
open Join20
namespace Mate20
set_option maxHeartbeats 4600000
set_option linter.unusedSectionVars false
variable {p : Nat} {s k a b x y u v r m t z i j n w L R E : Int} {ps : List Box} {q C D : Box}
variable {F G : Int → Int}

variable {N : Nat} {top : Bool} {d : Box}

variable {l : List Box} {P : Nat} {A B E₀ : Rat} {F₁ G₁ : Int → Rat}


/-- Both orientations of the list are allowed, but the shape is
measured after putting the unpaired edges horizontally. -/
def Conclusion (p N : Nat) (s : Int) (ps : List Box) :=
  (∀ f : Bool,∀ q∈ps,copyOf p N s f q →
    ∃ u v,[u,v].Sublist ps ∧ copyOf p N s f u ∧ copyOf p N s f v ∧ Cong u v) ∧
  ∀ q∈ps,copyOf p N s true q → copyOf p N s false q → False

theorem disjointPairs (v : Conclusion p N s ps) (a : q∈ps) (b : d∈ps)
    (l : copyOf p N s true q) (r : copyOf p N s false d) :
    ∃ u v w z,[u,v].Sublist ps ∧ [w,z].Sublist ps ∧ Cong u v ∧ Cong w z ∧
      copyOf p N s true u ∧ copyOf p N s true v ∧ copyOf p N s false w ∧ copyOf p N s false z ∧
      u≠w ∧ u≠z ∧ v≠w ∧ v≠z := by
  obtain ⟨u,i,h,x,y,c⟩ := v.1 _ _ a l
  obtain ⟨w,j,g,t,s',e⟩ := v.1 _ _ b r
  have a1 := v.2 u (h.subset (by simp)) x
  have b1 := v.2 i (h.subset (by simp)) y
  exact ⟨u,i,w,j,h,g,c,e,x,y,t,s',by grind⟩

theorem atEquality (hp : IsPrime p) (hq : IsPrime (p+2)) (lp : 11≤p)
    (g : EqualGrid s p ps) (e : exceptions ps=[C,D])
    (a : Poly.sides C=5) (b : Poly.sides D=5) (u : unpaired s C D .y)
    (v : imbalance s C=2/(p:Rat)) :
    ∃ k t,Frame p (p/3) s k t ps C D := by
  have := hp.2 3 (by decide) (by omega)
  have := hq.2 3 (by decide) (by omega)
  have n : p=3*(p/3)+2 := by omega
  have r : (p:Int)=3*((p/3:Nat):Int)+2 := by omega
  have l : Large p := ⟨hp,by omega⟩
  have H := (normalize l g e u).1
  have f := bySides H.cap a b
  obtain ⟨z,w⟩ := cleared g (by omega) (Int.le_of_lt H.cap.pos) v
  obtain ⟨t,_,j,y,_,_,_,h1,h2,x1,x2,x3,x4,i,o⟩ := (rigidity H r (.inr rfl) f).2 w
  have h : (p:Int)*(s-lengthDiff C)=3*(p/3:Nat)*s := by rw [Int.mul_sub,w,r];grind
  exact ⟨lengthDiff C,t,⟨⟨g,by omega,by omega,h,z,j,y,o⟩,hp,hq,n,e,H.cap,f,
    ⟨h1,h2,x1,x2,x3,x4⟩,i,w⟩⟩

theorem result (hp : IsPrime p) (hq : IsPrime (p+2)) (lp : 11≤p)
    (g : EqualGrid s p ps) (e : exceptions ps=[C,D])
    (a : Poly.sides C=5) (b : Poly.sides D=5) (u : unpaired s C D .y)
    (v : imbalance s C=2/(p:Rat)) (c : conditionE p s ps) :
    Conclusion p (p/3) s ps := by
  obtain ⟨k,t,H⟩ := atEquality hp hq lp g e a b u v
  exact ⟨fun _ _ m f => twice H c m f,fun _ m => noOverlap H m⟩

theorem backwards (c : conditionE p s ps) : conditionE p s ps.reverse := by
  have h : center ps.reverse=(center ps).reverse := List.filter_reverse
  rcases c with ⟨x,j⟩|v
  · left;refine ⟨x,?_⟩
    simpa only [h,dividesAt,List.mem_reverse] using j
  right
  intro q m
  rw [h,List.mem_reverse] at m
  exact v _ m

theorem backConclusion (h : Conclusion p N s ps.reverse) : Conclusion p N s ps := by
  refine ⟨?_,fun _ m => h.2 _ (List.mem_reverse.mpr m)⟩
  intro f q m v
  obtain ⟨a,b,i,j,o,g⟩ := h.1 f q (List.mem_reverse.mpr m) v
  exact ⟨b,a,by simpa using i.reverse,o,j,g.symm⟩

/-- Study 20, Theorem E. The seam alternative and the positive-exponent
alternative are both phrased on the completed frame. No seam position,
choice of arms, or location of the retained copies is prescribed. -/
theorem theoremE (hp : IsPrime p) (hq : IsPrime (p+2)) (lp : 11≤p)
    (g : EqualGrid s p ps) (e : exceptions ps=[C,D])
    (a : Poly.sides C=5) (b : Poly.sides D=5)
    (i : Two20.Axis) (x : parallel i C) (y : parallel i D)
    (v : imbalance s C=2/(p:Rat)) (c : conditionE p s (ps.map (orient i))) :
    Conclusion p (p/3) s (ps.map (orient i)) := by
  obtain ⟨w,z⟩ := orientGrid i g e
  have a1 := (orientSides i C).trans a
  have b1 := (orientSides i D).trans b
  have e1 := (orientBalance i s C).trans v
  rcases opposed w z x y with h|h
  · exact result hp hq lp w z a1 b1 h e1 c
  obtain ⟨r,t⟩ := reverseGrid w z
  exact backConclusion (result hp hq lp r t b1 a1 h ((sameBalance w z).trans e1) (backwards c))
end Mate20
