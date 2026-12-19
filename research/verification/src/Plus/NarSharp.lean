import Plus.NarAlmost
namespace Strip
open Poly Patch15 Narrow
set_option maxHeartbeats 2000000
variable {p : Nat} {k R W L : Int} {n : Nat}

theorem factorialRun (f : Frame p k R W L) (q : k=(n:Int)+3) (z : R=k*fac (n+2)) :
    OnePair (L*p) W ((p+24*k)*R) k := by
  have l := f.light;have y := f.kpos;have a := f.large
  have u := facPos (n+2)
  have j : n+2<p := by omega
  have no1 := facFree f.hp j
  have no2 := prod f.hp (interval (show 0<k by omega) (by omega)) no1
  rw [←z] at no2
  have o := prod f.hp (interval (show 0<48*k by omega) l.1) no2
  rw [←f.width] at o
  have d : (p:Int)∣(k-1)*(p*fac (n+2)) := ⟨(k-1)*fac (n+2),by grind⟩
  apply attach f z q
  exact stair f.hp j l.2.1
    (Int.mul_pos (show 0<k-1 by omega) (Int.mul_pos (show 0<(p:Int) by omega) u))
    ⟨fun h => (o h).elim,fun h => (h d).elim⟩
    ⟨48*k*k,by rw [f.width,z];grind⟩ ⟨(k-1)*p,by grind⟩
    (by rw [f.width,f.area,z,q];grind)

def scale (r : Row) := 4*prime*r.k*fac (r.k-1).toNat

/-- Same lower construction for 15.02, 16.01 and 17.01. No Y and no base
    cut is used. The single surplus copy is in the terminal bisection. -/
theorem sharp {r : Row} (h : r∈rows) :
    OnGrid r (scale r) ∧ ∃ w b A, Inputs r (scale r) w b A ∧ OnePair A w b r.k := by
  have l := (checkedRow h).1
  let n := (r.k-3).toNat
  have q : r.k=(n:Int)+3 := by unfold n;omega
  let R := r.k*fac (n+2)
  have y : 0<R := Int.mul_pos (by omega) (facPos _)
  have g : scale r=4*prime*R := by
    unfold scale R;rw [show (r.k-1).toNat=n+2 by omega];grind
  exact ⟨(primitive h).mpr ⟨_,y,g⟩,_,_,_,(atSide h g).mpr ⟨rfl,rfl,rfl⟩,
    factorialRun (datum h y) q rfl⟩

theorem zeroCase {r : Row} {ts : List Key} {A w b : Int} (h : r∈rows)
    (l : (ts.length:Int)=r.k) (q : Free A (.trap w b) ts) : ¬ts.Nodup := by
  intro d;have := atMostTwo q d;have := (checkedRow h).1;omega
end Strip
