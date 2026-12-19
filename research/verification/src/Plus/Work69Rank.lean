import Plus.Work69Spokes
open Poly hiding L R step
open HalfNet HalfNet.D Net45
namespace Rim69
set_option maxHeartbeats 4000000
variable {s : Int} {k : Nat} {ps qs : List Box} {p q h : Box} {v w x y z : V} {i j d : D}
variable {c b : Graph} {cs : List Graph}

def bothIn (l : List V) (e : Net45.Edge) := e.a∈l ∧ e.b∈l

theorem lengthMono {l m : List V} (n : l.Nodup) (h : l⊆m) : (l.length:Int)≤m.length := by
  have t' : tot l (fun v => 1) ≤ tot l (fun v => tot m (fun w => tag (w=v))) := by
    apply minTot;intro v i;exact someTag (h i) rfl
  rw [oneTot,swapTot] at t'
  refine Int.le_trans t' ?_
  rw [←oneTot m];apply minTot;intro v _
  rw [delta n]
  unfold tag;split <;> decide

/-- Grow a vertex set along an internal edge. The number of internal
edges supported on the chosen set increases at every step. -/
theorem grow (g : Placed p c) (n : Nat) (b : n<c.nodes.length) :
    ∃l : List V,l⊆c.nodes ∧ l.Nodup ∧ l.length=n+1 ∧
      (n:Int)≤tot c.edges (fun e => tag (bothIn l e)) := by
  induction n with
  | zero =>
    obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ g.nonempty
    refine ⟨[x],by simpa using m,by simp,rfl,?_⟩
    rw [Int.natCast_zero,←zeroTot c.edges]
    apply minTot;intros;unfold tag;split <;> decide
  | succ n ih =>
    obtain ⟨l,f,t,u,q⟩ := ih (by omega)
    have w : ∃x∈c.nodes,x∉l := by
      apply Classical.byContradiction
      intro h
      have a : c.nodes⊆l := by
        intro x m;apply Classical.byContradiction;exact fun r => h ⟨x,m,r⟩
      have := lengthMono g.nv a
      omega
    obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil l (by intro e;rw [e] at u;simp at u)
    obtain ⟨y,i,z,j,d,o,k,e,v,r⟩ := g.conn (fun a => a∈l) ⟨_,f m,m⟩ w
    refine ⟨z::l,List.cons_subset.mpr ⟨j,f⟩,List.nodup_cons.mpr ⟨o,t⟩,by simp [u],?_⟩
    have a : bothIn (z::l) e ∧ ¬bothIn l e := by
      simp only [bothIn,List.mem_cons];grind
    have H : 1≤tot c.edges (fun b => tag (bothIn (z::l) b ∧ ¬bothIn l b)) := someTag v a
    have Q : tot c.edges (fun b => tag (bothIn (z::l) b ∧ ¬bothIn l b)) =
        tot c.edges (fun b => tag (bothIn (z::l) b))-tot c.edges (fun b => tag (bothIn l b)) := by
      rw [←subTot]
      apply changeTot
      intro t _
      exact (tagSub (by simp only [bothIn,List.mem_cons];grind)).symm
    omega

theorem nonnegative (g : Placed p c) : 0≤c.g := by
  have h := g.nonempty
  have u : 0<c.nodes.length := List.length_pos_iff.mpr h
  obtain ⟨l,m,_,_,q⟩ := grow g (c.nodes.length-1) (by omega)
  have t : tot c.edges (fun e => tag (bothIn l e)) ≤ c.e := by
    apply minTot;intro e _
    have f : bothIn l e → c.inner e := fun i => ⟨m i.1,m i.2⟩
    unfold tag;split <;> split <;> grind
  unfold Graph.g;omega

end Rim69
