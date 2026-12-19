import Plus.Peeling
namespace Peel
set_option maxHeartbeats 1800000
structure Frame where
  N : Rat
  p : Rat
  r : Rat
  s : Rat
  big : 2 ≤ N
  mul : N*p*2=1
  rad : 2*r=2*N^2-1
  radD : 2*s=2*N^2+p^2
namespace Frame
def W (f : Frame) := f.N-f.p
def H (f : Frame) := f.N+f.p
def A (f : Frame) := seq f.r f.N
def B (f : Frame) := seq f.r f.W
def D (f : Frame) := seq f.s (f.s/f.H)
variable (f : Frame)
theorem Npos : 0<f.N := by have := f.big;grind
theorem ppos : 0<f.p := by
  apply small f.Npos
  have := f.mul;grind
theorem psmall : 4*f.p ≤ 1 := by
  have := Rat.mul_le_mul_of_nonneg_right f.big (show 0≤f.p from Rat.le_of_lt f.ppos)
  have := f.mul
  grind
theorem wpos : 0<f.W := by have := f.psmall;have := f.big;unfold W;grind
theorem hpos : 0<f.H := by have := f.Npos;have := f.ppos;unfold H;grind
theorem rp : 3<f.r := by
  have a := f.big;have b := f.rad
  have := Rat.mul_le_mul_of_nonneg_left a (show 0≤f.N by grind)
  grind
theorem gap : f.r<f.s ∧ f.s<f.r+1 := by
  have a := f.rad;have b := f.radD;have c := f.psmall;have d := f.ppos
  have := Rat.mul_le_mul_of_nonneg_right c (show 0≤f.p by grind)
  have pp := Rat.mul_pos d d
  grind
theorem sp : 3<f.s := by have := f.gap;have := f.rp;grind
theorem root : f.N*f.W=f.r := by
  have a := f.rad;have b := f.mul;unfold W;grind
theorem D0 : f.D 0*f.H=f.s := by
  have := f.hpos
  exact Rat.div_mul_cancel (by grind)
theorem dp : 0<f.s/f.H := by
  have := f.sp
  rw [Rat.div_def]
  exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr f.hpos)
theorem AA : f.A 1*f.N=f.r-1 := by
  have h := f.rp
  have g := prod f.Npos 0 (R:=f.r) (by grind)
  change f.A 1*f.N=_ at g;grind
theorem BB : f.B 1*f.W=f.r-1 := by
  have h := f.rp
  have g := prod f.wpos 0 (R:=f.r) (by grind)
  change f.B 1*f.W=_ at g;grind
theorem DD : f.D 1*f.D 0=f.s-1 := by
  have h := f.sp
  have g := prod f.dp 0 (R:=f.s) (by grind)
  change f.D 1*f.D 0=_ at g;grind
theorem d1eq : f.D 1*f.s=f.H*(f.s-1) := by
  calc
    _ = f.D 1*(f.D 0*f.H) := by rw [f.D0]
    _ = _ := by rw [←Rat.mul_assoc,f.DD];grind
theorem dBounds : (f.N<2*f.D 0 ∧ f.D 0<f.H) ∧ (f.N<2*f.D 1 ∧ f.D 1<f.H) := by
  have m := f.mul; have a := f.radD;have b := f.D0;have c := f.sp;have d := f.ppos
  have t := Rat.mul_pos d d
  have hh := f.hpos
  have e := f.d1eq
  have rel : f.H=f.N+f.p := rfl
  have u := Rat.mul_pos (show 0<f.s-2 by grind) hh
  have xp := Rat.mul_pos d (show 0<f.s by grind)
  refine ⟨⟨small hh ?_,small hh ?_⟩,⟨small (show 0<f.s by grind) ?_,small (show 0<f.s by grind) ?_⟩⟩
  all_goals unfold H at *;grind

theorem baseCross :
    f.A 0>f.B 1 ∧ f.B 1>f.A 2 ∧ f.B 0>f.D 1 ∧ f.D 1>f.A 1 ∧ f.A 1>f.B 2 := by
  have hp := f.ppos; have hn := f.Npos; have hw := f.wpos
  have hr := f.rp; have hs := f.sp; have h0 := f.root
  have a := f.AA;have b := f.BB
  have d := f.d1eq
  have a1 : 0<f.A 1 := pos hn _ (by grind)
  have b1 : 0<f.B 1 := pos hw _ (by grind)
  have a2 : f.A 2*f.A 1=f.r-2 := by
    have q := prod hn 1 (R:=f.r) (by grind)
    change f.A 2*f.A 1=_ at q;grind
  have b2 : f.B 2*f.B 1=f.r-2 := by
    have q := prod hw 1 (R:=f.r) (by grind)
    change f.B 2*f.B 1=_ at q;grind
  have pair : f.r-2<f.A 1*f.B 1 := by
    apply small (show 0<f.r by grind)
    have e : f.A 1*f.B 1*f.r=(f.r-1)^2 := by
      calc
        _ = (f.A 1*f.N)*(f.B 1*f.W) := by rw [← h0];grind
        _ = _ := by rw [a,b];grind
    rw [e,show (f.r-1)^2=(f.r-2)*f.r+1 by grind];grind
  change f.B 1<f.N ∧ f.A 2<f.B 1 ∧ f.D 1<f.W ∧ f.A 1<f.D 1 ∧ f.B 2<f.A 1
  refine ⟨small hw ?_,small a1 ?_,small (show 0<f.s by grind) ?_,?_,small b1 ?_⟩
  · grind
  · grind
  · have u := f.psmall;have q := f.mul;have w := f.radD
    have l := Rat.mul_pos hp (show 0<1-f.p^2 by
      have := Rat.mul_le_mul_of_nonneg_right u (Rat.le_of_lt hp);grind)
    have g := congrArg (fun v => v*f.p) w
    have j := congrArg (fun v => v*f.N) q
    dsimp only at g j
    unfold W H at *
    grind
  · have g := f.gap; have p := f.mul
    have c : f.N*f.H=f.r+1 := by unfold H;have := f.rad;grind
    apply small (Rat.mul_pos hn (show 0<f.s by grind))
    have j : f.A 1*(f.N*f.s)=(f.r-1)*f.s := by rw [←Rat.mul_assoc,a]
    have k : f.D 1*(f.N*f.s)=(f.r+1)*(f.s-1) := by
      calc
        _ = f.N*(f.D 1*f.s) := by grind
        _ = _ := by rw [d,←Rat.mul_assoc,c]
    grind
  · grind

theorem base2 (i : Nat) (hi : i ≤ 2) (q : f.N = 2) : 1<f.A i ∧ 1<f.B i := by
  have rr := f.rad;have pp := f.mul;have a := f.AA;have b := f.BB
  have r : 2*f.r=7 := by rw [q] at rr;grind
  have w : 4*f.W=7 := by unfold W;rw [q] at *;grind
  have a1 : 4*f.A 1=5 := by rw [q] at a;grind
  have b1 : 7*f.B 1=10 := by
    have k := congrArg (fun z => z*f.B 1) w;dsimp only at k;grind
  have A2 := prod f.Npos 1 (R:=f.r) (by grind)
  have B2 := prod f.wpos 1 (R:=f.r) (by grind)
  change f.A 2*f.A 1=_ at A2
  change f.B 2*f.B 1=_ at B2
  have z : f.A 0=f.N := rfl
  have u : f.B 0=f.W := rfl
  have g := congrArg (fun z => z*f.A 2) a1
  have j := congrArg (fun z => z*f.B 2) b1
  dsimp only at g j
  have split : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases split with rfl|rfl|rfl <;> grind
end Frame
end Peel
