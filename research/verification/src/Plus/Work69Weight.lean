import Plus.Work69Budget
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Floor69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

open Poly.Edge

theorem uniformArea (g : Dissection s k ps) (l : ∀p∈qs,p∈ps) :
    (k:Int)*agg Box.area qs=6*qs.length*s^2 := by
  have u := Join20.equalOfPerfect g
  induction qs with
  | nil => simp [agg]
  | cons p t ih =>
    have h := ih (fun _ m => l _ (List.mem_cons_of_mem _ m))
    have r := u.areas _ (l p List.mem_cons_self)
    simp only [agg,List.length_cons,Int.natCast_add,Int.natCast_one]
    grind

theorem weightSplit (g : Dissection s k ps) (r : Division (hex s) qs)
    (y : OneSplit ps qs) (h : qs.length<k) :
    ∃p∈qs,p∉ps ∧ (∀q∈qs,q≠p → q∈ps) ∧ (k:Int)*p.area=6*((k:Int)+1-qs.length)*s^2 := by
  have t := Few.areaSum r.valid r.ok r.cover
  rw [show (hex s).area=6*s^2 by simp only [hex,Box.area];grind] at t
  have z : 0<6*s^2 := by
    rw [show s^2=s*s by grind]
    exact Int.mul_pos (by decide) (Int.mul_pos g.side g.side)
  have p : ∃p∈qs,p∉ps := by
    apply Classical.byContradiction;intro no
    have e := uniformArea (qs:=qs) g (fun p m => Classical.byContradiction (fun u => no ⟨p,m,u⟩))
    rw [t] at e
    have f : ((k:Int)-qs.length)*(6*s^2)=0 := by grind
    have := Int.mul_pos (show 0<(k:Int)-qs.length by omega) z;omega
  obtain ⟨p,m,n⟩ := p
  have each : ∀q∈qs,q≠p → q∈ps := fun _ b i => (y _ b _ m i).resolve_right n
  refine ⟨p,m,n,each,?_⟩
  have d := List.perm_cons_erase m
  have ne := (List.nodup_cons.mp (d.nodup_iff.mp r.nodup)).1
  have f := uniformArea (qs:=qs.erase p) g (fun q b =>
    each q (List.mem_of_mem_erase b) (by rintro rfl;exact ne b))
  have eq : agg Box.area qs=agg Box.area (p::qs.erase p) := by
    have perm (u v : List Box) (m : u.Perm v) : agg Box.area u=agg Box.area v := by
      induction m <;> (try simp only [agg]) <;> omega
    exact perm _ _ d
  rw [eq,agg] at t
  rw [d.length_eq,List.length_cons,Int.natCast_add,Int.natCast_one]
  grind

/-- A single clear tile of weight five suffices to prune the catalogue.
Nothing is required about its position in the cyclic order. -/
def Bulk (s : Int) (F : Gates) :=
  ∃p : Box,p.ok ∧ Under p (hex s) ∧ Clear F p ∧ 9*p.area=30*s^2

theorem bulk (g : Dissection s 9 ps) (r : Division (hex s) qs)
    (h : OneSplit ps qs) (n : qs.length=5) : Bulk s (gate qs) := by
  obtain ⟨p,m,_,_,w⟩ := weightSplit g r h (by omega)
  refine ⟨p,r.ok _ m,r.sub m,fun _ _ t => ⟨p,m,t⟩,?_⟩
  rw [n] at w
  norm_cast at w

#print axioms weightSplit

end Floor69
