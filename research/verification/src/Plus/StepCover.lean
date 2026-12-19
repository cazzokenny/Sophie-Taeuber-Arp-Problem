import Plus.StepFactors
import Plus.StepTable
open Poly
namespace Gaps05
set_option maxHeartbeats 1600000
variable {p : Nat} {a b c x i j d f g s : Int}

theorem shape3 (u : (a+b-c)%3≠0) (v : (a+c-b)%3≠0) (w : (b+c-a)%3≠0) :
    (a%3≠0 ∧ b%3=a%3 ∧ c%3=a%3) ∨
    (a%3≠0 ∧ b%3=0 ∧ c%3=0) ∨
    (b%3≠0 ∧ a%3=0 ∧ c%3=0) ∨
    (c%3≠0 ∧ a%3=0 ∧ b%3=0) := by
  rw [Int.sub_emod,Int.add_emod] at u v w
  rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with e|e|e <;>
    rcases (show b%3=0 ∨ b%3=1 ∨ b%3=2 by omega) with f|f|f <;>
    rcases (show c%3=0 ∨ c%3=1 ∨ c%3=2 by omega) with g|g|g <;>
    rw [e,f,g] at u v w ⊢ <;> first | decide | (revert u v w;decide)

theorem cover3 (A : Factor p i a (c-b) d) (B : Factor p (i+j) b (c-a) f)
    (C : Factor p j c (b-a) g) (u : (a+b-c)%3≠0) (v : (a+c-b)%3≠0)
    (w : (b+c-a)%3≠0) : ternary (p%24) i j (d,f,g) = true := by
  obtain ⟨r,t⟩ := A.trit
  obtain ⟨q,z⟩ := B.trit
  obtain ⟨y,m⟩ := C.trit
  simp only [ternary,eq3,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    beq_iff_eq,beq_eq_false_iff_ne]
  rcases shape3 u v w with ⟨h,h1,h2⟩|⟨h,h1,h2⟩|⟨h,h1,h2⟩|⟨h,h1,h2⟩
  · have := r h;have := q (by omega);have := y (by omega)
    left;left;left;exact ⟨⟨by omega,by omega⟩,by omega⟩
  · have := r h;have := z (by omega);have := m (by omega)
    left;left;right;exact ⟨⟨by omega,by omega⟩,by omega⟩
  · have := q h;have := t (by omega);have := m (by omega)
    left;right;exact ⟨⟨by omega,by omega⟩,by omega⟩
  · have := y h;have := t (by omega);have := z (by omega)
    right;exact ⟨⟨by omega,by omega⟩,by omega⟩

theorem root8 (l : a*(a-x)=6*i*p*s^2) :
    a%8∈roots (p%24) (x%8) (s%2) i := by
  have y : s^2%4=s%2 := by have := Zig.parity s;omega
  have k : 6*i*p*s^2%8=6*i*p*(s%2)%8 := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    obtain ⟨b,t⟩ := (show (4:Int)∣s^2-s%2 by omega)
    have : 6*i*p*s^2-6*i*p*(s%2)=8*(3*i*p*b) := by
      rw [show s^2=4*b+s%2 by omega];grind
    omega
  have e : (a%8*(a%8-x%8))%8=(6*i*↑(p%24:Nat)*(s%2))%8 := by
    rw [Int.mul_emod (a%8),Int.emod_emod,←Int.sub_emod,←Int.mul_emod,l,k,
      Int.mul_emod,Int.mul_emod (6*i),Int.mul_emod (6*i*↑(p%24:Nat)),
      Int.mul_emod (6*i) (↑(p%24:Nat)),show (↑(p%24:Nat):Int)%8=p%8 by omega]
  rw [roots,List.mem_filter]
  refine ⟨by simp;omega,?_⟩
  exact beq_iff_eq.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e)

theorem cover8 (A : Factor p i a (c-b) d) (B : Factor p (i+j) b (c-a) f)
    (C : Factor p j c (b-a) g) (odd : p%2=1) (u : (a+b-c)%2=1)
    (l : a*(c-b)=6*i*p*s^2) (m : c*(b-a)=6*j*p*s^2) :
    (d,f,g) ∈ codes (p%24) i j := by
  let x := a+b-c
  have w : x%8∈([1,3,5,7] : List Int) := by simp [x];omega
  have h : s%2∈([0,1] : List Int) := by simp;omega
  have y := root8 (x:=x) (a:=a) (p:=p) (i:=i) (s:=s) (by unfold x;grind)
  have z := root8 (x:=x) (a:=b) (p:=p) (i:=i+j) (s:=s) (by unfold x;grind)
  refine List.mem_flatMap.mpr ⟨_,w,List.mem_flatMap.mpr ⟨_,h,List.mem_flatMap.mpr
    ⟨_,y,List.mem_map.mpr ⟨_,z,?_⟩⟩⟩⟩
  unfold code
  dsimp only [x]
  rw [A.binary odd (by omega) (by omega) (by omega),B.binary odd (by omega)
    (by omega) (by omega),C.binary odd (by omega) (by omega) (by omega)]

theorem residue (hp : IsPrime p) (lp : 11≤p) : p%24∈residues := by
  obtain ⟨u,v⟩ := unitLaws hp lp
  simp [residues];omega

theorem cutDown {r : Nat} (hr : r∈residues) (ij : (i,j)∈casesIJ)
    (cell : small r i j=true) (h : (d,f,g)∈codes r i j) (q : allowed r i j (d,f,g)) :
    d=f ∧ d=g := by
  have l := List.all_eq_true.mp (List.all_eq_true.mp sieve r hr) (i,j) ij
  simp only [cell,Bool.not_true,Bool.false_or] at l
  have z := List.all_eq_true.mp l _ h
  simpa only [q,Bool.not_true,Bool.false_or,diagonal,Bool.and_eq_true,beq_iff_eq] using z
end Gaps05
