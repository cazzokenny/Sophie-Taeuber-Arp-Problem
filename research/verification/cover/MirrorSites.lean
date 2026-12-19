import MirrorCells
open Poly hiding L R step
open HalfNet hiding start around
open HalfNet.D Net45 Weave Dual69 Fan70 Polygon72 Turn73 Search74
open System75 Transfer76 Rebuild77 Batch79 Rename79 Screening85
namespace Mirror95
set_option maxHeartbeats 3000000
variable {s : Int} {k r i j : Nat} {ps ys : List Box} {c b : Graph} {f h : V → Box}
variable {p q : Box} {v w : V} {vs : List V} {M : V → Word} {d : D}
local notation "flipB" => Trident.backwards


theorem permBy {α : Type} [DecidableEq α] {a b : List α}
    (u : a.Nodup) (v : b.Nodup) (p : ∀x,x∈a ↔ x∈b) : a.Perm b := by
  apply List.perm_iff_count.mpr
  intro x
  simp only [u.count,v.count,p]

theorem mapOnce {α β : Type} {g : α → β} {l : List α}
    (m : l.Nodup) (t : Function.Injective g) : (l.map g).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp m).imp (fun h j => h (t j))

theorem pairedCell (p : Box) (v : V) (d : D) : both (flipB p) (rv v) (rd d) ↔ both p v d := by
  rw [both,(reflectCells _ _ _).1,(reflectCells _ _ _).2,vv,dd,both,and_comm]

theorem reflectedCut : cuts (hex s) (ps.map flipB) (rv v) (rd d) ↔ cuts (hex s) ps v d := by
  have e := pairedCell (hex s) v d
  rw [show flipB (hex s)=hex s by simp [Trident.backwards,hex]] at e
  have j : gate (ps.map flipB) (rv v) (rd d) ↔ gate ps v d := by
    constructor
    · rintro ⟨q,n,t⟩
      obtain ⟨p,m,rfl⟩ := List.mem_map.mp n
      exact ⟨_,m,(pairedCell _ _ _).mp t⟩
    rintro ⟨p,m,t⟩
    exact ⟨_,List.mem_map_of_mem m,(pairedCell _ _ _).mpr t⟩
  rw [cuts,e,j,cuts]

theorem threeIff : Triple s (ps.map flipB) (rv v) ↔ Triple s ps v := by
  have u : Function.Injective rd := by
    intro i j h;simpa only [dd] using congrArg rd h
  constructor
  · rintro ⟨a,b,c,x,y,z,i,j,l⟩
    have e (d) (m : cuts (hex s) (ps.map flipB) (rv v) d) : cuts (hex s) ps v (rd d) :=
      reflectedCut.mp (by rw [dd];exact m)
    exact ⟨_,_,_,e a x,e b y,e c z,fun h => i (u h),fun h => j (u h),fun h => l (u h)⟩
  rintro ⟨a,b,c,x,y,z,i,j,l⟩
  exact ⟨_,_,_,reflectedCut.mpr x,reflectedCut.mpr y,reflectedCut.mpr z,
    fun h => i (u h),fun h => j (u h),fun h => l (u h)⟩

theorem nodeIff (a : Atlas (hex s) ps [c]) : v∈c.nodes ↔ Deep (hex s) v ∧ Triple s ps v := by
  have j := a.placed c List.mem_cons_self
  constructor
  · intro m
    exact ⟨j.core _ m,(nodeStop a m).resolve_left (fun h => h (j.core _ m))⟩
  rintro ⟨m,e⟩
  have t : Stop s ps v := .inr e
  obtain ⟨_,_,_,x,_⟩ := e
  obtain ⟨y,i,(⟨rfl,_⟩|⟨rfl,_⟩)|l⟩ := ray a x
  · exact (j.ends _ i).1.mp m
  · exact (j.ends _ i).2.mp m
  exact (noStop a i l.1 t).elim

theorem sites (a : Atlas (hex s) ps [c]) (u : Atlas (hex s) (ps.map flipB) [b]) :
    b.nodes.Perm (c.nodes.map rv) := by
  apply permBy (u.placed _ List.mem_cons_self).nv
    (mapOnce (a.placed _ List.mem_cons_self).nv (by
      intro x y e;simpa only [vv] using congrArg rv e))
  intro v
  have n (x) : rv x∈b.nodes ↔ x∈c.nodes := by rw [nodeIff u,deep,threeIff,nodeIff a]
  constructor
  · intro h
    exact List.mem_map.mpr ⟨rv v,(n _).mp (by rw [vv];exact h),vv _⟩
  intro l
  obtain ⟨x,i,rfl⟩ := List.mem_map.mp l
  exact (n x).mpr i

#print axioms sites
end Mirror95
