import Plus.FitPair
open Contact hiding side
open Rect
namespace Fit20
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {p m n : Nat} {d s k i j a b : Int} {e v : Box} {xs ys zs : List Box}
  {q C D : Poly.Box} {ps : List Poly.Box} {X Y x y h w : Rat}
open Split20 Poly.Edge
variable {g : I} {top : Bool} {idx : choices m}

structure Double (p m : Nat) (xs ys : List Box) : Prop where
  left : endPair p m xs
  right : endPair p m ys
  unique : (xs.dropLast++ys.dropLast).Pairwise (fun u v => ¬armMatch p m u v)

theorem armSub (r : p=3*m+2) (l : 3≤m) (e : Double p m xs ys) :
    (panels p m xs.dropLast++panels p m ys.dropLast).Pairwise unequal := by
  rw [panels,panels,←List.map_append,List.pairwise_map]
  exact e.unique.imp (fun {u v} h w => h ((matching r l u v).mp (fun z => z w)))

theorem sublistDistinct (r : p=3*m+2) (l : 3≤m) (o : m%2=1) (hq : Poly.IsPrime (p+2))
    (H : Split20.Built p idx xs ys) {us vs : List Box}
    (u : Square m us) (v : Square m vs) (z : Double p m us vs) :
    (join (side p) xs ys++(panels p m us.dropLast++panels p m vs.dropLast)).Pairwise unequal := by
  refine List.pairwise_append.mpr ⟨distinctMiddle r l o hq H,armSub r l z,?_⟩
  intro e a d c
  rcases List.mem_append.mp c with c|c
  · obtain ⟨d,w,rfl⟩ := List.mem_map.mp c
    unfold unequal;rw [(dims _ _ _).1,(dims _ _ _).2]
    exact noCross r l o hq H u _ a d ((List.dropLast_sublist _).subset w)
  obtain ⟨d,w,rfl⟩ := List.mem_map.mp c
  unfold unequal;rw [(dims _ _ _).1,(dims _ _ _).2]
  exact noCross r l o hq H v _ a d ((List.dropLast_sublist _).subset w)

theorem legMeasure (U : Scale p d s k) (f : Panel p m xs) (v : clear d xs) (top : Bool)
    (e : Box) (w : e∈xs) : measured p d s e (arm s k top (grid d e)) := by
  obtain ⟨a,b,c⟩ := f.good e w
  obtain ⟨i,j,l,o⟩ := v e w
  exact (plainMeasure U (v e w) (armForm _ _ _ (i.lt j U.pos a) (l.lt o U.pos b)) c).1

theorem double (U : Scale p d s k) (hp : Poly.IsPrime p) (r : p=3*m+2)
    (w : Square m xs) (v : Square m ys) (g : Core p m zs)
    (e : Double p m xs ys) (c : clear d (zs++(panels p m xs++panels p m ys)))
    (a : (zs++(panels p m xs.dropLast++panels p m ys.dropLast)).Pairwise unequal) :
    Twice p (layout s k d (panels p m xs) (panels p m ys) zs) := by
  simp only [clear,List.forall_mem_append] at c
  obtain ⟨l,A,B,z,i,h,f⟩ := remove (s:=s) (k:=k) (top:=true) hp r w c.2.1 e.left rfl
  obtain ⟨t,C,D,y,j,o,b⟩ := remove (s:=s) (k:=k) (top:=false) hp r v c.2.2 e.right rfl
  have m1 := (coreList U g c.1).2.1
  have q := keep f b m1 (legMeasure U (enlarge r w) c.2.1 true)
    (legMeasure U (enlarge r v) c.2.2 false) a
  have num : (layout s k d (panels p m xs.dropLast) (panels p m ys.dropLast) zs).length=p-2 := by
    simp only [layout,paint,panels,List.length_append,List.length_map,List.length_dropLast,
      w.size,v.size,g.len]
    have := w.lower;omega
  unfold layout at num q ⊢
  rw [h,o] at q num
  rw [z,y]
  exact ⟨paint d (mid s) zs++l,t,A,B,C,D,by simp [List.append_assoc],i,j,
    by simpa only [List.append_assoc] using num,by simpa only [List.append_assoc] using q⟩
end Fit20
