import Plus.StepSecondCase
open Poly Gaps05 Guill05
namespace Gap47
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {a b c d f g : Int} {s : Nat}

theorem alternatives (h : (d,f,g) ∈ row (47%24) 1 1) :
    (d=1 ∧ f=1 ∧ g=1) ∨ (d=6 ∧ f=3 ∧ g=2) ∨
    (d=1 ∧ f=3 ∧ g=6) ∨ (d=6 ∧ f=1 ∧ g=3) := by
  have m : (row (47%24) 1 1).all (fun z =>
      z==(1,1,1) || z==(6,3,2) || z==(1,3,6) || z==(6,1,3))=true := by decide +kernel
  simpa only [Bool.or_eq_true,beq_iff_eq,Prod.mk.injEq,or_assoc] using
    List.all_eq_true.mp m _ h

theorem products (n : Normal 47 1 1 s a b c) :
    ∃ (d f g u v w : Int), (d,f,g)∈row (47%24) 1 1 ∧
      a*b=d*f*(u*v)^2 ∧ a*c=d*g*(u*w)^2 ∧ b*c=f*g*(v*w)^2 ∧
      ¬47∣a*b ∧ ¬47∣a*c ∧ ¬47∣b*c := by
  obtain ⟨d,A⟩ := n.fa
  obtain ⟨f,B⟩ := n.fb
  obtain ⟨g,C⟩ := n.fc
  obtain ⟨u,h⟩ := A.left
  obtain ⟨v,k⟩ := B.left
  obtain ⟨w,j⟩ := C.left
  have r := n.member ⟨prime47,by decide,by decide,by decide,by decide,by decide⟩ A B C
  have l := u47 A.unitP B.unitP;have m := u47 A.unitP C.unitP;have t := u47 B.unitP C.unitP
  unfold orient at r
  split at r
  · exact ⟨_,_,_,u,v,w,r,by rw [h,k];grind,by rw [h,j];grind,by rw [k,j];grind,l,m,t⟩
  exact ⟨_,_,_,u,v,w,r,by rw [h,k];grind,by rw [h,j];grind,by rw [k,j];grind,l,m,t⟩

theorem nonmultiple {x y z : Int} (e : x=y*z^2) (g : ¬47∣x) : ¬47∣z := by
  intro m
  apply g
  rw [e,show z^2=z*z by grind]
  exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_right m)

theorem reducedHit {A B C x y z : Int} (n : Normal 47 1 1 s a b c) (l : 0<s)
    (r : a*b=A*x^2) (q : a*c=B*y^2) (w : b*c=C*z^2)
    (i : ¬47∣a*b) (j : ¬47∣a*c) (k : ¬47∣b*c) : Hit A B C s := by
  have e := n.gapA
  have f := n.gapC
  exact ⟨x,y,z,l,by rw [←q,←r];grind,by rw [←w,←q];grind,
    nonmultiple r i,nonmultiple q j,nonmultiple w k⟩

theorem eliminate (n : Normal 47 1 1 s a b c) (l : 0<s) : Trial 47 1 1 s := by
  obtain ⟨d,f,g,u,v,w,h,r,q,k,i,j,m⟩ := products n
  have e := n.gapA;have t := n.gapC
  rcases alternatives h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨l,u*v,u*w,v*w,by grind,by grind⟩
  · have h := reducedHit (A:=2) (B:=3) (C:=6) (x:=3*u*v) (y:=2*u*w) (z:=v*w) n l
      (by rw [r];grind) (by rw [q];grind) (by rw [k];grind) i j m
    obtain ⟨_,_,_,_,z⟩ := hit h
    exact False.elim (firstCase z)
  · have h := reducedHit (A:=3) (B:=6) (C:=2) (x:=u*v) (y:=u*w) (z:=3*v*w) n l
      (by rw [r];grind) (by rw [q];grind) (by rw [k];grind) i j m
    obtain ⟨_,_,_,_,z⟩ := hit h
    exact False.elim (secondCase z)
  have h := reducedHit (A:=6) (B:=2) (C:=3) (x:=u*v) (y:=3*u*w) (z:=v*w) n l
    (by rw [r];grind) (by rw [q];grind) (by rw [k];grind) i j m
  obtain ⟨_,_,_,_,z⟩ := hit h
  exact False.elim (thirdCase z)

theorem noTriple : ¬Gaps 47 1 1 := by
  rintro ⟨_,_,_,_,_,_,u,v⟩
  obtain ⟨t,⟨lt,x,y,z,e⟩,r⟩ := Zig.minimum (integral u v)
  obtain ⟨s,rfl⟩ := even (by decide) e (by decide) (by decide) (by decide) (by decide)
  obtain ⟨v,w,q,m,k⟩ := align prime47 e
  obtain ⟨a,b,c,n⟩ := normalize ⟨prime47,by decide,by decide,by decide,by decide,by decide⟩ ⟨lt,r⟩ q m k
  exact r s (by omega) (eliminate n (by omega))

theorem four : Minimum (Has 47) 4 ∧ Minimum (Fits 47) 4 :=
  ⟨⟨witness47.has,fun _ => lowerFour prime47 (by decide) noTriple⟩,
   ⟨witness47,fun _ h => lowerFour prime47 (by decide) noTriple h.has⟩⟩

theorem noncongruent : ¬Congruent 282 := by
  intro h
  have := four.1.2 3 (fromTriangle prime47 (by decide) h)
  omega

theorem threeExamples : Minimum (Has 23) 3 ∧ Minimum (Has 47) 4 ∧ Minimum (Has 73) 3 :=
  ⟨twoMore.1,four.1,twoMore.2⟩
#print axioms noncongruent
#print axioms threeExamples
end Gap47
