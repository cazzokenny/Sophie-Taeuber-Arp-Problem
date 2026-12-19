import Plus.StepLawGroup
namespace Curve05
set_option maxHeartbeats 1400000
variable {A B : Rat} {s : Smooth A B} {P : Point A B}

def mult (s : Smooth A B) (P : Point A B) (n : Nat) := (group s).times P n

theorem multZero (s : Smooth A B) (P : Point A B) : mult s P 0=.infinity := rfl
theorem multOne (s : Smooth A B) (P : Point A B) : mult s P 1=P := leftId _
theorem multSum (s : Smooth A B) (P : Point A B) (m n : Nat) :
    mult s P (m+n)=plus (mult s P m) (mult s P n) := (group s).timesAdd P m n

theorem cancelRight (s : Smooth A B) {P Q R : Point A B} (e : plus Q P=plus R P) : Q=R :=
  cancelLeft s (P:=P) (by rw [commute s P Q,e,commute s])

theorem multInj (h : ¬(group s).FiniteOrder P) (m n : Nat) (a : mult s P m=mult s P n) :
    m=n := by
  have le (k l : Nat) (d : mult s P k=mult s P l) : k≤l := by
    by_cases x : k≤l
    · exact x
    have q : mult s P (k-l)=.infinity := by
      apply cancelLeft s (P:=mult s P l)
      rw [←multSum,show l+(k-l)=k by omega,d,rightId]
    exact False.elim (h ⟨_,show 0<k-l by omega,q⟩)
  exact Nat.le_antisymm (le m n a) (le n m a.symm)

def scaleZ (s : Smooth A B) (P : Point A B) (k : Int) :=
  plus (mult s P k.toNat) (opp (mult s P (-k).toNat))

theorem balance (s : Smooth A B) (P : Point A B) (k : Int) :
    plus (scaleZ s P k) (mult s P (-k).toNat)=mult s P k.toNat := by
  unfold scaleZ
  rw [associative s,commute s (opp _),invSum,rightId]

theorem scaledPair (s : Smooth A B) (P : Point A B) (k : Int) (u v : Nat)
    (e : k=(u:Int)-v) : plus (scaleZ s P k) (mult s P v)=mult s P u := by
  apply cancelRight s (P:=mult s P (-k).toNat)
  rw [associative s,commute s (mult s P v),←associative s,balance,←multSum,←multSum,
    show k.toNat+v=u+(-k).toNat by omega]

theorem scaleAdd (s : Smooth A B) (P : Point A B) (k l : Int) :
    scaleZ s P (k+l)=plus (scaleZ s P k) (scaleZ s P l) := by
  apply cancelRight s (P:=mult s P ((-k).toNat+(-l).toNat))
  rw [scaledPair s P (k+l) (k.toNat+l.toNat) _ (by omega),multSum,multSum,exchange s,
    balance,balance]

theorem scaleInj (h : ¬(group s).FiniteOrder P) (k l : Int)
    (e : scaleZ s P k=scaleZ s P l) : k=l := by
  have t : mult s P (k.toNat+(-l).toNat)=mult s P (l.toNat+(-k).toNat) := by
    rw [←scaledPair s P k _ ((-k).toNat+(-l).toNat) (by omega),e,scaledPair s P l (l.toNat+(-k).toNat) _ (by omega)]
  have := multInj h _ _ t
  omega
end Curve05
