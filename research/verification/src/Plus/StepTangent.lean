import Plus.StepConic
open Poly Gaps05 Guill05
namespace Gap47
set_option maxHeartbeats 1700000
variable {A B k U V X Z T : Int} {q : Nat}
theorem primeUnit (h : IsPrime q) (l : 3<q) (n : q≠47) : ¬(q:Int)∣47 := by
  intro e
  have g : q∣47 := Int.natCast_dvd_natCast.mp e
  have := Nat.le_of_dvd (by decide : 0<47) g
  exact prime47.2 q h.1 (by omega) (Nat.dvd_iff_mod_eq_zero.mp g)

theorem Conic.unitL (e : Conic A B k U V X Z T) (u : 47∣B*V*Z-A*U*X) :
    ¬47∣L A B k U V X Z T := by
  intro h
  apply e.unit
  unfold L at h
  obtain ⟨v,h⟩ := h
  obtain ⟨b,u⟩ := u
  exact ⟨v+b-k*T,by grind⟩

theorem Conic.separate (e : Conic A B k U V X Z T) (u : 47∣B*V*Z-A*U*X) :
    Separated (L A B k U V X Z T) (A*B*L A B k U V X Z (-T)) := by
  intro q hp l x y
  have w := Zig.remove hp ((e.smoothA.mul e.smoothB) q hp l) y
  have ne : q≠47 := by intro a;subst q;exact e.unitL u x
  have p := primeUnit hp l ne
  have g := e.smoothK q hp l
  have t : (q:Int)∣T := by
    apply Zig.remove hp g
    apply Zig.remove hp p
    apply Zig.remove hp (a:=2) (smallUnit (by decide) (by decide) q hp l)
    exact Zig.viaD (Int.dvd_sub x w) (by unfold L;grind)
  have s : (q:Int)∣B*V*Z+A*U*X :=
    Zig.viaD (Int.dvd_sub x (Int.dvd_mul_of_dvd_right (b:=47*k) t)) (by unfold L;grind)
  have m : (q:Int)∣(B*V*Z)^2-(A*U*X)^2 :=
    Zig.viaD (Int.dvd_mul_of_dvd_left (c:=B*V*Z-A*U*X) s) (by grind)
  have a := e.base;have b := e.test
  have z : (q:Int)∣47*(k*(B*Z^2)) := by
    apply Zig.viaD (Int.dvd_sub m (Int.dvd_mul_of_dvd_right (b:=A*U^2*47*k*T) t))
    rw [show (B*V*Z)^2-(A*U*X)^2=(B*V^2-A*U^2)*(B*Z^2)+A*U^2*(B*Z^2-A*X^2) by grind,a,b]
    grind
  exact e.prim q hp l (sqDvd hp (Zig.remove hp (e.smoothB q hp l)
    (Zig.remove hp g (Zig.remove hp p z)))) t

theorem Conic.classify (e : Conic A B k U V X Z T) (u : 47∣B*V*Z-A*U*X) :
    PositiveClass (L A B k U V X Z T) := by
  have l := e.nonneg
  have n : L A B k U V X Z T≠0 := fun z => e.unitL u (by rw [z];exact Int.dvd_zero _)
  exact support (by omega) e.product (e.separate u)

theorem PositiveClass.square (h : PositiveClass X) (n : ¬47∣X) :
    47∣X^23-1 := by
  obtain ⟨d,u,k,v⟩ := h
  have m : d∈classes := by simp [classes];omega
  have q := readSign prime47 (by decide) n m v
  have t : sign (47%24) d=1 := by rcases k with rfl|rfl|rfl|rfl <;> decide
  rw [t] at q
  exact q

theorem Conic.symbol (e : Conic A B k U V X Z T) : 47∣(2*B*V*Z)^23-1 := by
  obtain ⟨Y,j,m⟩ := e.align
  have c := e.change j (Or.inl rfl)
  have t := (c.classify m).square (c.unitL m)
  have w : (↑(47:Nat):Int)∣2*B*V*Z-L A B k U V Y Z T := by
    obtain ⟨b,h⟩ := m
    exact ⟨b-k*T,by unfold L;grind⟩
  exact Zig.viaD (Int.dvd_add (congrPow w 23) t) (by grind)
end Gap47
