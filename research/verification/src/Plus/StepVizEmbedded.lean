import Plus.StepVizMarkedNet
open Poly Poly.Lengths Peel Exact
namespace Frame09
namespace Marked
open Exact.Data
set_option maxHeartbeats 2800000
theorem complete {N m r : Nat} (d : Data N m r) (h : 24≤m) (hp : IsPrime N)
    (distinct : ((gold N m r++arm N m true++arm N m false).map (short N)).Pairwise Unequal) :
    ∃ s ps, Dissection s N ps ∧ Embedded (d.X true 24,d.X true 25) s ps := by
  obtain ⟨s,hs,u,v,a,b,e,me,ma,mb,hu,hv,ps,c,o,z,mark⟩ := network d h hp
  have names := (me.join ma).join mb
  have keys := finalKeys d.pc (t:=d.t) hu hv (e:=e) (a:=a) (b:=b)
    (names.bars d.area d.pn d.pa distinct)
  have cnt := countAll d.cnt (by have := d.rem;omega) h
  rw [←names.length] at cnt
  have l := congrArg List.length z
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_map] at cnt l
  refine ⟨s,ps,⟨hs,by have := d.big;omega,by omega,fun i hi => (o i hi).1,c,?_,?_⟩,mark⟩
  · intro i hi
    rw [count_area i (o i hi).1]
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,(o i hi).2]
    have g := congrArg (fun x : Rat => x*(s:Rat)^2) d.area
    dsimp only at g;grind
  · rw [←z,List.nodup_iff_pairwise_ne,List.pairwise_map] at keys
    exact keys.imp (fun u h => u (conKey h s))


theorem connected {p : Nat} (hp : IsPrime p) (l : 73≤p) :
    ∃ m r,∃ d : Data p m r,24≤m ∧ FrameResult d (d.X true 24) (d.X true 25) ∧
      ∃ s ps,Dissection s p ps ∧ Embedded (d.X true 24,d.X true 25) s ps := by
  have a := hp.2 2 (by decide) (by omega)
  have b := hp.2 3 (by decide) (by omega)
  obtain ⟨m,k,t⟩ := Lengths.splitCount p l (by omega) b
  let d := Data.init (N:=p) (m:=m) (r:=1+m%2) (by omega) (by omega) (by omega)
  refine ⟨m,_,d,k,Frame09.assemble hp l k d,complete d k hp ?_⟩
  by_cases z : 260≤m
  · exact d.tailDistinct z (by omega)
  have s := Poly.Lengths.distinct m k (by omega)
  unfold lengths at s
  unfold gold
  rw [t]
  simp only [Nat.add_assoc] at s ⊢
  exact s
#print axioms connected
end Marked
end Frame09
