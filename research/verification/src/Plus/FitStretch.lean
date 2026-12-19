import Plus.FitMeasure
open Contact Rect
namespace Fit20
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n : Nat} {d s k i j a b : Int} {e v : Box} {xs ys zs : List Box}
  {q C D : Poly.Box} {ps : List Poly.Box} {X Y x y h w : Rat}
open Split20 Poly.Edge
variable {g : I} {top : Bool} {idx : choices m}


def stretch (p m : Nat) (e : Box) : Box :=
  ⟨(3*m:Nat)*e.l,(3*m:Nat)*e.r,(p:Rat)*e.b,(p:Rat)*e.t⟩

def panels (p m : Nat) (xs : List Box) := xs.map (stretch p m)

theorem dims (p m : Nat) (e : Box) :
    (stretch p m e).w=(physical p m e).1 ∧ (stretch p m e).h=(physical p m e).2 := by
  simp only [stretch,physical,Box.w,Box.h];grind

structure Panel (p m : Nat) (xs : List Box) : Prop where
  len : xs.length=m
  good : ∀ e∈xs,e.l<e.r ∧ e.b<e.t ∧ e.w*e.h=amount p
  fill : cover xs ((3*m:Nat):Rat) p

theorem enlarge (r : p=3*m+2) (z : Square m xs) : Panel p m (panels p m xs) := by
  have l := z.lower
  refine ⟨by rw [panels,List.length_map,z.size],?_,?_⟩
  · intro e h
    obtain ⟨d,w,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,a,_,_,b,_⟩ := z.correct _ w
    have i := Rat.natCast_pos.mpr (show 0<3*m by omega)
    have j := Rat.natCast_pos.mpr (show 0<p by omega)
    refine ⟨Rat.mul_lt_mul_of_pos_left a i,Rat.mul_lt_mul_of_pos_left b j,?_⟩
    rw [(dims _ _ _).1,(dims _ _ _).2]
    have v := z.unit d w
    simp only [physical,amount,Rat.natCast_mul,show ((3:Nat):Rat)=3 by decide]
    have := congrArg (fun x => (3:Rat)*p*x) v
    dsimp only at this;grind
  intro f g
  have h := integration z.pack (fun x => f ((3*m:Nat)*x)) (fun y => g (p*y))
  have eq : total (panels p m xs) (weight f g)=
      total xs (weight (fun x => f ((3*m:Nat)*x)) (fun y => g (p*y))) := by
    simp only [panels,total,List.map_map];rfl
  rw [eq,h];grind

theorem matching (r : p=3*m+2) (l : 3≤m) (e v : Box) :
    ¬unequal (stretch p m e) (stretch p m v) ↔ armMatch p m e v := by
  have a := Rat.natCast_pos.mpr (show 0<p by omega)
  have b : Mate20.W p m*(p:Rat)=((3*m:Nat):Rat) := by
    rw [Mate20.W,Rat.mul_assoc,Rat.inv_mul_cancel _ (by grind),Rat.mul_one]
  have c (e : Box) : (stretch p m e).w=Mate20.W p m*e.w*(p:Rat) ∧
      (stretch p m e).h=e.h*(p:Rat) := by
    rw [(dims _ _ _).1,(dims _ _ _).2]
    simp only [physical];grind
  have j (u v : Rat) : u*(p:Rat)=v*p ↔ u=v := ⟨fun h => Peel.canc a h,by grind⟩
  simp only [unequal,armMatch,Mate20.samePair,(c e).1,(c e).2,(c v).1,(c v).2,j];grind

theorem panelsDistinct (hp : Poly.IsPrime p) (r : p=3*m+2)
    (f : Square m xs) (g : Square m ys) (k : (xs++ys).Pairwise (fun u v => u.w≠v.w)) :
    (panels p m xs++panels p m ys).Pairwise unequal := by
  rw [panels,panels,←List.map_append,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ k
  intro e d v h u i
  have a := (matching r f.lower e d).mp (fun c => c i)
  apply u
  rcases List.mem_append.mp v with j|j <;> rcases List.mem_append.mp h with z|z
  · exact Mate20.armMatches hp r f f j z a
  · exact Mate20.armMatches hp r f g j z a
  · exact Mate20.armMatches hp r g f j z a
  exact Mate20.armMatches hp r g g j z a

theorem joinedDistinct (r : p=3*m+2) (l : 3≤m) (o : m%2=1) (hq : Poly.IsPrime (p+2))
    (H : Split20.Built p idx xs ys) {us vs : List Box}
    (u : Square m us) (v : Square m vs)
    (j : (panels p m us++panels p m vs).Pairwise unequal) :
    (join (side p) xs ys++(panels p m us++panels p m vs)).Pairwise unequal := by
  refine List.pairwise_append.mpr ⟨distinctMiddle r l o hq H,j,?_⟩
  intro e a d c
  rcases List.mem_append.mp c with c|c
  · obtain ⟨d,w,rfl⟩ := List.mem_map.mp c
    unfold unequal;rw [(dims _ _ _).1,(dims _ _ _).2];exact noCross r l o hq H u _ a d w
  obtain ⟨d,w,rfl⟩ := List.mem_map.mp c
  unfold unequal;rw [(dims _ _ _).1,(dims _ _ _).2];exact noCross r l o hq H v _ a d w
end Fit20
