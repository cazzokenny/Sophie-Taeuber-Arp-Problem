import Plus.Ring65DropT10000
import Plus.Ring65DropT10110
import Plus.Ring65DropT20010
import Plus.Ring65DropT21110
import Plus.Ring65DropT50011
import Plus.Ring65DropT51100
import Plus.Ring65DropT41110
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Ring65
set_option maxHeartbeats 4000000
variable {p q : Box} {ps qs : List Box} {s : Int} {k : Nat}
variable {v w x y z u : V} {d i j : D} {c b : Graph} {cs : List Graph} {e r : Net45.Edge}
variable {F : Gates} {f l h t r₁ r₂ r₃ r₄ : D}

open Shape
def removed (k : Nat) : List (Shape × Flags) :=
  [(T1,⟨false,false,false,false⟩),
   (T1,⟨false,true,true,false⟩),
   (T2,⟨false,false,true,false⟩),
   (T2,⟨true,true,true,false⟩),
   (T5,⟨false,false,true,true⟩),
   (T5,⟨true,true,false,false⟩)] ++
  if k=13 then [] else [(T4,⟨true,true,true,false⟩)]

def remaining (k : Nat) := registry.filter (fun a => decide (a∉removed k))

theorem survivor {t : Shape} {z : Flags} (u : Narrow04.Index k)
    (h : run s k t z) : (t,z)∉removed k := by
  unfold removed
  split <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact excludeT10000 u h
    · exact excludeT10110 u h
    · exact excludeT20010 u h
    · exact excludeT21110 u h
    · exact excludeT50011 u h
    · exact excludeT51100 u h
  rintro ((⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨rfl,rfl⟩)
  · exact excludeT10000 u h
  · exact excludeT10110 u h
  · exact excludeT20010 u h
  · exact excludeT21110 u h
  · exact excludeT50011 u h
  · exact excludeT51100 u h
  · exact excludeT41110 u (by assumption) h

theorem remainingCount (u : Narrow04.Index k) :
    (remaining k).length=(if k=13 then 75 else 74) := by
  rcases u with rfl|rfl|rfl|rfl <;> decide

def Unresolved (s : Int) (k : Nat) :=
  ∃i z,(i,z)∈remaining k ∧ run s k i z

theorem keep (u : Narrow04.Index k) (h : Possible s k) : Unresolved s k := by
  obtain ⟨i,z,m,t⟩ := h
  exact ⟨i,z,List.mem_filter.mpr ⟨m,decide_eq_true (survivor u t)⟩,t⟩

theorem residual (u : Narrow04.Index k) (g : Dissection s k ps)
    (b : Division (hex s) qs) (j : Joins ps qs) (l : 2≤qs.length) (h : qs.length≤5) :
    qs.length=5 ∧ Unresolved s k := by
  obtain ⟨m,r⟩ := eightyOne u g b j l h
  exact ⟨m,keep u r⟩

theorem componentAlternative (u : Narrow04.Index k) (g : Dissection s k ps) :
    ∃n,Weave.Count s ps n ∧ 0<n ∧ 1+4*n≤k ∧ (1+5*n≤k ∨ Unresolved s k) := by
  obtain ⟨n,w,p,h,_⟩ := Weave.componentCount u g
  exact ⟨n,w,p,h,(countOrSystem u g w).imp_right (fun t => keep u (branchOf t))⟩

theorem conclusion (u : Narrow04.Index k) (g : Dissection s k ps)
    (r : ¬Unresolved s k) : NoSmall (hex s) ps ∧
      ∃n,Weave.Count s ps n ∧ 0<n ∧ 1+5*n≤k ∧
        (k=10 → n=1 ∧ ∀v w,active (hex s) (cuts (hex s) ps) v →
          active (hex s) (cuts (hex s) ps) w → Weave.Walk s ps v w) ∧
        (k=11 ∨ k=13 → n≤2) ∧ (k=17 → n≤3) :=
  finish u g (fun t => r (keep u (branchOf t)))
#print axioms remainingCount
#print axioms residual
#print axioms componentAlternative
#print axioms conclusion

end Ring65
