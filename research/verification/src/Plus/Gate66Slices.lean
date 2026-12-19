import Plus.Gate66Batch
open Ring65
namespace Gate66

variable {k d : Nat} {t : Shape} {z : Flags} {w : Five}
variable {f : Five → Packet} {ws vs ex : List Five} {cs : List Cert}

def Sift (k : Nat) (t : Shape) (z : Flags) (ex ws : List Five) :=
  ∀{v : Five}, v ∈ ws → gets k t z v → v∈ex

theorem stitch (a : Sift k t z ex ws) (b : Sift k t z ex vs) :
    Sift k t z ex (ws++vs) := by
  intro v h g
  exact (List.mem_append.mp h).elim (fun r => a r g) (fun r => b r g)

theorem stripValid (q : ∀u,Projected k u t z d (f u))
    (h : batch d f ex ws cs=true) : Sift k t z ex ws :=
  fun m g => batchSound q h m g

theorem together {gate : Five → Bool}
    (a : ∀{w},gets k t z w → gate w=true)
    (b : Sift k t z ex ws) (v : (orders k).filter gate=ws)
    (m : w∈orders k) (g : gets k t z w) : w∈ex := by
  apply b _ g
  rw [←v]
  exact List.mem_filter.mpr ⟨m,a g⟩

end Gate66
