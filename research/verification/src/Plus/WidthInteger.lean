import Plus.WidthSlots
import Plus.ZigHeight
import Plus.BoxDen
open Mixed Poly
namespace Drift
set_option maxHeartbeats 1800000

def Clear (m : Nat) (s : V Rat) (u : V Int) :=
  (u.x:Rat)=m*s.x ∧ (u.y:Rat)=m*s.y ∧ (u.z:Rat)=m*s.z ∧ (u.v:Rat)=m*s.v
def Multiple (p : Nat) (u w : V Int) := ∃ k : Int, ∃ r : V Int,
  w.x=k*u.x+p*r.x ∧ w.y=k*u.y+p*r.y ∧
  w.z=k*u.z+p*r.z ∧ w.v=k*u.v+p*r.v
def value (m n p : Nat) (u w : V Int) := mixedQ u w-6*(p:Int)*m*n
variable {m n p : Nat} {s t : V Rat} {u w : V Int}

theorem Clear.len (a : Clear m s u) : (↑(L u):Rat)=m*L s := by
  obtain ⟨x,_,_,v⟩ := a;unfold L;rw [Rat.intCast_add,x,v];grind

theorem Clear.area (a : Clear m s u) (e : Q s=3*(p:Rat)) :
    Q u=3*(p:Int)*m^2 := by
  obtain ⟨x,y,z,v⟩ := a
  apply Rat.intCast_inj.mp
  simp only [Q,Rat.intCast_mul,Rat.intCast_natCast,Rat.intCast_ofNat,Rat.intCast_pow,
    Rat.intCast_add,Rat.intCast_sub,x,y,z,v]
  have := congrArg (fun l : Rat => (m:Rat)^2*l) e;dsimp only [Q] at this;grind

theorem costInt (a : Clear m s u) (b : Clear n t w)
    (e : Q s=3*(p:Rat)) (f : Q t=3*(p:Rat)) :
    (value m n p u w:Rat) = (m:Rat)*n*distance s t := by
  obtain ⟨x,y,z,v⟩ := a
  obtain ⟨x',y',z',v'⟩ := b
  simp only [distance,e,f,value,mixedQ,Rat.intCast_add,Rat.intCast_mul,
    Rat.intCast_sub,Rat.intCast_natCast,Rat.intCast_ofNat,x,y,z,v,x',y',z',v'];grind

theorem firstPower (a : Q u=3*(p:Int)*m^2) (l : Multiple p u w) :
    (p:Int) ∣ value m n p u w := by
  obtain ⟨k,r,x,y,z,v⟩ := l
  refine ⟨6*k*m^2+mixedQ u r-6*m*n,?_⟩
  have := congrArg (fun j : Int => k*j) a
  dsimp only [Q] at this
  simp only [value,mixedQ,x,y,z,v];grind

theorem differenceCost (a : Q u=3*(p:Int)*m^2) (b : Q w=3*(p:Int)*n^2) :
    (m:Int)*n*value m n p u w = -Q (subV (scaleV (n:Int) u) (scaleV (m:Int) w)) := by
  have h := congrArg (fun l : Int => (n:Int)^2*l) a
  have k := congrArg (fun l : Int => (m:Int)^2*l) b
  dsimp only [Q] at h k
  simp only [Q,value,mixedQ,subV,scaleV];grind

theorem clearGcd {x : Rat} {i j : Int} (a : (m:Rat)*x=p*(i:Rat))
    (b : (n:Rat)*x=p*(j:Rat)) :
    ∃ t : Int, (Nat.gcd m n:Rat)*x=p*(t:Rat) := by
  induction m using Nat.strongRecOn generalizing n i j with
  | ind m ih =>
    by_cases h : m=0
    · rw [h,Nat.gcd_zero_left];exact ⟨j,b⟩
    rw [Nat.gcd_rec]
    apply ih _ (Nat.mod_lt _ (by omega)) (i:=j-i*↑(n/m)) (j:=i) _ a
    have k := congrArg (fun y : Nat => (y:Rat)*x) (Nat.mod_add_div n m)
    have l := congrArg (fun y : Rat => y*↑(n/m:Nat)) a
    dsimp only at l k
    simp only [Rat.natCast_add,Rat.natCast_mul] at k
    rw [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_natCast]
    grind
end Drift
