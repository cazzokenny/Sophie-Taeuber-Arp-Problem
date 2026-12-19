import Plus.FiveBase
open Poly Junction Peel Few HalfNet
namespace Five
set_option maxHeartbeats 2000000
variable {s : Int} {a b c d e : Box}
theorem Table.r0 (h : Table s a b c d e) : Table s a b c d e := h
theorem passr0_0 (h : R 0 a b) : R 0 a b := by
  simp only [R] at *;omega
theorem passr0_1 (h : R 1 a b) : R 1 a b := by
  simp only [R] at *;omega
theorem passr0_2 (h : R 2 a b) : R 2 a b := by
  simp only [R] at *;omega
theorem passr0_3 (h : R 3 a b) : R 3 a b := by
  simp only [R] at *;omega
theorem passr0_4 (h : R 4 a b) : R 4 a b := by
  simp only [R] at *;omega
theorem passr0_5 (h : R 5 a b) : R 5 a b := by
  simp only [R] at *;omega
theorem Table.r1 (h : Table s a b c d e) : Table s (turn (turn (turn (turn (turn a))))) (turn (turn (turn (turn (turn b))))) (turn (turn (turn (turn (turn c))))) (turn (turn (turn (turn (turn d))))) (turn (turn (turn (turn (turn e))))) := h.rot.rot.rot.rot.rot
theorem passr1_0 (h : R 1 a b) : R 0 (turn (turn (turn (turn (turn a))))) (turn (turn (turn (turn (turn b))))) := by
  simp only [R,turn] at *;omega
theorem passr1_1 (h : R 2 a b) : R 1 (turn (turn (turn (turn (turn a))))) (turn (turn (turn (turn (turn b))))) := by
  simp only [R,turn] at *;omega
theorem passr1_2 (h : R 3 a b) : R 2 (turn (turn (turn (turn (turn a))))) (turn (turn (turn (turn (turn b))))) := by
  simp only [R,turn] at *;omega
theorem passr1_3 (h : R 4 a b) : R 3 (turn (turn (turn (turn (turn a))))) (turn (turn (turn (turn (turn b))))) := by
  simp only [R,turn] at *;omega
theorem passr1_4 (h : R 5 a b) : R 4 (turn (turn (turn (turn (turn a))))) (turn (turn (turn (turn (turn b))))) := by
  simp only [R,turn] at *;omega
theorem passr1_5 (h : R 0 a b) : R 5 (turn (turn (turn (turn (turn a))))) (turn (turn (turn (turn (turn b))))) := by
  simp only [R,turn] at *;omega
theorem Table.r2 (h : Table s a b c d e) : Table s (turn (turn (turn (turn a)))) (turn (turn (turn (turn b)))) (turn (turn (turn (turn c)))) (turn (turn (turn (turn d)))) (turn (turn (turn (turn e)))) := h.rot.rot.rot.rot
theorem passr2_0 (h : R 2 a b) : R 0 (turn (turn (turn (turn a)))) (turn (turn (turn (turn b)))) := by
  simp only [R,turn] at *;omega
theorem passr2_1 (h : R 3 a b) : R 1 (turn (turn (turn (turn a)))) (turn (turn (turn (turn b)))) := by
  simp only [R,turn] at *;omega
theorem passr2_2 (h : R 4 a b) : R 2 (turn (turn (turn (turn a)))) (turn (turn (turn (turn b)))) := by
  simp only [R,turn] at *;omega
theorem passr2_3 (h : R 5 a b) : R 3 (turn (turn (turn (turn a)))) (turn (turn (turn (turn b)))) := by
  simp only [R,turn] at *;omega
theorem passr2_4 (h : R 0 a b) : R 4 (turn (turn (turn (turn a)))) (turn (turn (turn (turn b)))) := by
  simp only [R,turn] at *;omega
theorem passr2_5 (h : R 1 a b) : R 5 (turn (turn (turn (turn a)))) (turn (turn (turn (turn b)))) := by
  simp only [R,turn] at *;omega
theorem Table.r3 (h : Table s a b c d e) : Table s (turn (turn (turn a))) (turn (turn (turn b))) (turn (turn (turn c))) (turn (turn (turn d))) (turn (turn (turn e))) := h.rot.rot.rot
theorem passr3_0 (h : R 3 a b) : R 0 (turn (turn (turn a))) (turn (turn (turn b))) := by
  simp only [R,turn] at *;omega
theorem passr3_1 (h : R 4 a b) : R 1 (turn (turn (turn a))) (turn (turn (turn b))) := by
  simp only [R,turn] at *;omega
theorem passr3_2 (h : R 5 a b) : R 2 (turn (turn (turn a))) (turn (turn (turn b))) := by
  simp only [R,turn] at *;omega
theorem passr3_3 (h : R 0 a b) : R 3 (turn (turn (turn a))) (turn (turn (turn b))) := by
  simp only [R,turn] at *;omega
theorem passr3_4 (h : R 1 a b) : R 4 (turn (turn (turn a))) (turn (turn (turn b))) := by
  simp only [R,turn] at *;omega
theorem passr3_5 (h : R 2 a b) : R 5 (turn (turn (turn a))) (turn (turn (turn b))) := by
  simp only [R,turn] at *;omega
theorem Table.r4 (h : Table s a b c d e) : Table s (turn (turn a)) (turn (turn b)) (turn (turn c)) (turn (turn d)) (turn (turn e)) := h.rot.rot
theorem passr4_0 (h : R 4 a b) : R 0 (turn (turn a)) (turn (turn b)) := by
  simp only [R,turn] at *;omega
theorem passr4_1 (h : R 5 a b) : R 1 (turn (turn a)) (turn (turn b)) := by
  simp only [R,turn] at *;omega
theorem passr4_2 (h : R 0 a b) : R 2 (turn (turn a)) (turn (turn b)) := by
  simp only [R,turn] at *;omega
theorem passr4_3 (h : R 1 a b) : R 3 (turn (turn a)) (turn (turn b)) := by
  simp only [R,turn] at *;omega
theorem passr4_4 (h : R 2 a b) : R 4 (turn (turn a)) (turn (turn b)) := by
  simp only [R,turn] at *;omega
theorem passr4_5 (h : R 3 a b) : R 5 (turn (turn a)) (turn (turn b)) := by
  simp only [R,turn] at *;omega
theorem Table.r5 (h : Table s a b c d e) : Table s (turn a) (turn b) (turn c) (turn d) (turn e) := h.rot
theorem passr5_0 (h : R 5 a b) : R 0 (turn a) (turn b) := by
  simp only [R,turn] at *;omega
theorem passr5_1 (h : R 0 a b) : R 1 (turn a) (turn b) := by
  simp only [R,turn] at *;omega
theorem passr5_2 (h : R 1 a b) : R 2 (turn a) (turn b) := by
  simp only [R,turn] at *;omega
theorem passr5_3 (h : R 2 a b) : R 3 (turn a) (turn b) := by
  simp only [R,turn] at *;omega
theorem passr5_4 (h : R 3 a b) : R 4 (turn a) (turn b) := by
  simp only [R,turn] at *;omega
theorem passr5_5 (h : R 4 a b) : R 5 (turn a) (turn b) := by
  simp only [R,turn] at *;omega
theorem Table.f0 (h : Table s a b c d e) : Table s (turn (turn (turn (turn (mirror a))))) (turn (turn (turn (turn (mirror b))))) (turn (turn (turn (turn (mirror c))))) (turn (turn (turn (turn (mirror d))))) (turn (turn (turn (turn (mirror e))))) := h.mir.rot.rot.rot.rot
theorem passf0_0 (h : R 0 a b) : R 0 (turn (turn (turn (turn (mirror a))))) (turn (turn (turn (turn (mirror b))))) := by
  simp only [R,mirror,turn] at *;omega
theorem passf0_1 (h : R 5 a b) : R 1 (turn (turn (turn (turn (mirror a))))) (turn (turn (turn (turn (mirror b))))) := by
  simp only [R,mirror,turn] at *;omega
theorem passf0_2 (h : R 4 a b) : R 2 (turn (turn (turn (turn (mirror a))))) (turn (turn (turn (turn (mirror b))))) := by
  simp only [R,mirror,turn] at *;omega
theorem passf0_3 (h : R 3 a b) : R 3 (turn (turn (turn (turn (mirror a))))) (turn (turn (turn (turn (mirror b))))) := by
  simp only [R,mirror,turn] at *;omega
theorem passf0_4 (h : R 2 a b) : R 4 (turn (turn (turn (turn (mirror a))))) (turn (turn (turn (turn (mirror b))))) := by
  simp only [R,mirror,turn] at *;omega
theorem passf0_5 (h : R 1 a b) : R 5 (turn (turn (turn (turn (mirror a))))) (turn (turn (turn (turn (mirror b))))) := by
  simp only [R,mirror,turn] at *;omega
theorem Table.f1 (h : Table s a b c d e) : Table s (turn (turn (turn (turn (turn (mirror a)))))) (turn (turn (turn (turn (turn (mirror b)))))) (turn (turn (turn (turn (turn (mirror c)))))) (turn (turn (turn (turn (turn (mirror d)))))) (turn (turn (turn (turn (turn (mirror e)))))) := h.mir.rot.rot.rot.rot.rot
theorem passf1_0 (h : R 1 a b) : R 0 (turn (turn (turn (turn (turn (mirror a)))))) (turn (turn (turn (turn (turn (mirror b)))))) := by
  simp only [R,mirror,turn] at *;omega
theorem passf1_1 (h : R 0 a b) : R 1 (turn (turn (turn (turn (turn (mirror a)))))) (turn (turn (turn (turn (turn (mirror b)))))) := by
  simp only [R,mirror,turn] at *;omega
theorem passf1_2 (h : R 5 a b) : R 2 (turn (turn (turn (turn (turn (mirror a)))))) (turn (turn (turn (turn (turn (mirror b)))))) := by
  simp only [R,mirror,turn] at *;omega
theorem passf1_3 (h : R 4 a b) : R 3 (turn (turn (turn (turn (turn (mirror a)))))) (turn (turn (turn (turn (turn (mirror b)))))) := by
  simp only [R,mirror,turn] at *;omega
theorem passf1_4 (h : R 3 a b) : R 4 (turn (turn (turn (turn (turn (mirror a)))))) (turn (turn (turn (turn (turn (mirror b)))))) := by
  simp only [R,mirror,turn] at *;omega
theorem passf1_5 (h : R 2 a b) : R 5 (turn (turn (turn (turn (turn (mirror a)))))) (turn (turn (turn (turn (turn (mirror b)))))) := by
  simp only [R,mirror,turn] at *;omega
theorem Table.f2 (h : Table s a b c d e) : Table s (mirror a) (mirror b) (mirror c) (mirror d) (mirror e) := h.mir
theorem passf2_0 (h : R 2 a b) : R 0 (mirror a) (mirror b) := by
  simp only [R,mirror] at *;omega
theorem passf2_1 (h : R 1 a b) : R 1 (mirror a) (mirror b) := by
  simp only [R,mirror] at *;omega
theorem passf2_2 (h : R 0 a b) : R 2 (mirror a) (mirror b) := by
  simp only [R,mirror] at *;omega
theorem passf2_3 (h : R 5 a b) : R 3 (mirror a) (mirror b) := by
  simp only [R,mirror] at *;omega
theorem passf2_4 (h : R 4 a b) : R 4 (mirror a) (mirror b) := by
  simp only [R,mirror] at *;omega
theorem passf2_5 (h : R 3 a b) : R 5 (mirror a) (mirror b) := by
  simp only [R,mirror] at *;omega
theorem Table.f3 (h : Table s a b c d e) : Table s (turn (mirror a)) (turn (mirror b)) (turn (mirror c)) (turn (mirror d)) (turn (mirror e)) := h.mir.rot
theorem passf3_0 (h : R 3 a b) : R 0 (turn (mirror a)) (turn (mirror b)) := by
  simp only [R,mirror,turn] at *;omega
theorem passf3_1 (h : R 2 a b) : R 1 (turn (mirror a)) (turn (mirror b)) := by
  simp only [R,mirror,turn] at *;omega
theorem passf3_2 (h : R 1 a b) : R 2 (turn (mirror a)) (turn (mirror b)) := by
  simp only [R,mirror,turn] at *;omega
theorem passf3_3 (h : R 0 a b) : R 3 (turn (mirror a)) (turn (mirror b)) := by
  simp only [R,mirror,turn] at *;omega
theorem passf3_4 (h : R 5 a b) : R 4 (turn (mirror a)) (turn (mirror b)) := by
  simp only [R,mirror,turn] at *;omega
theorem passf3_5 (h : R 4 a b) : R 5 (turn (mirror a)) (turn (mirror b)) := by
  simp only [R,mirror,turn] at *;omega
theorem Table.f4 (h : Table s a b c d e) : Table s (turn (turn (mirror a))) (turn (turn (mirror b))) (turn (turn (mirror c))) (turn (turn (mirror d))) (turn (turn (mirror e))) := h.mir.rot.rot
theorem passf4_0 (h : R 4 a b) : R 0 (turn (turn (mirror a))) (turn (turn (mirror b))) := by
  simp only [R,mirror,turn] at *;omega
theorem passf4_1 (h : R 3 a b) : R 1 (turn (turn (mirror a))) (turn (turn (mirror b))) := by
  simp only [R,mirror,turn] at *;omega
theorem passf4_2 (h : R 2 a b) : R 2 (turn (turn (mirror a))) (turn (turn (mirror b))) := by
  simp only [R,mirror,turn] at *;omega
theorem passf4_3 (h : R 1 a b) : R 3 (turn (turn (mirror a))) (turn (turn (mirror b))) := by
  simp only [R,mirror,turn] at *;omega
theorem passf4_4 (h : R 0 a b) : R 4 (turn (turn (mirror a))) (turn (turn (mirror b))) := by
  simp only [R,mirror,turn] at *;omega
theorem passf4_5 (h : R 5 a b) : R 5 (turn (turn (mirror a))) (turn (turn (mirror b))) := by
  simp only [R,mirror,turn] at *;omega
theorem Table.f5 (h : Table s a b c d e) : Table s (turn (turn (turn (mirror a)))) (turn (turn (turn (mirror b)))) (turn (turn (turn (mirror c)))) (turn (turn (turn (mirror d)))) (turn (turn (turn (mirror e)))) := h.mir.rot.rot.rot
theorem passf5_0 (h : R 5 a b) : R 0 (turn (turn (turn (mirror a)))) (turn (turn (turn (mirror b)))) := by
  simp only [R,mirror,turn] at *;omega
theorem passf5_1 (h : R 4 a b) : R 1 (turn (turn (turn (mirror a)))) (turn (turn (turn (mirror b)))) := by
  simp only [R,mirror,turn] at *;omega
theorem passf5_2 (h : R 3 a b) : R 2 (turn (turn (turn (mirror a)))) (turn (turn (turn (mirror b)))) := by
  simp only [R,mirror,turn] at *;omega
theorem passf5_3 (h : R 2 a b) : R 3 (turn (turn (turn (mirror a)))) (turn (turn (turn (mirror b)))) := by
  simp only [R,mirror,turn] at *;omega
theorem passf5_4 (h : R 1 a b) : R 4 (turn (turn (turn (mirror a)))) (turn (turn (turn (mirror b)))) := by
  simp only [R,mirror,turn] at *;omega
theorem passf5_5 (h : R 0 a b) : R 5 (turn (turn (turn (mirror a)))) (turn (turn (turn (mirror b)))) := by
  simp only [R,mirror,turn] at *;omega
theorem Table.sw0 (h : Table s a b c d e) : Table s b a c d e := h.permute (List.Perm.swap b a [c,d,e])
theorem Table.sw1 (h : Table s a b c d e) : Table s a c b d e := h.permute (List.Perm.cons a (List.Perm.swap c b [d,e]))
theorem Table.sw2 (h : Table s a b c d e) : Table s a b d c e := h.permute (List.Perm.cons a (List.Perm.cons b (List.Perm.swap d c [e])))
theorem Table.sw3 (h : Table s a b c d e) : Table s a b c e d := h.permute (List.Perm.cons a (List.Perm.cons b (List.Perm.cons c (List.Perm.swap e d []))))
theorem Table.pabcde (h : Table s a b c d e) : Table s a b c d e := h
theorem Table.pabced (h : Table s a b c d e) : Table s a b c e d := h.sw3
theorem Table.pabdce (h : Table s a b c d e) : Table s a b d c e := h.sw2
theorem Table.pabdec (h : Table s a b c d e) : Table s a b d e c := h.sw2.sw3
theorem Table.pabecd (h : Table s a b c d e) : Table s a b e c d := h.sw3.sw2
theorem Table.pabedc (h : Table s a b c d e) : Table s a b e d c := h.sw3.sw2.sw3
theorem Table.pacbde (h : Table s a b c d e) : Table s a c b d e := h.sw1
theorem Table.pacbed (h : Table s a b c d e) : Table s a c b e d := h.sw1.sw3
theorem Table.pacdbe (h : Table s a b c d e) : Table s a c d b e := h.sw1.sw2
theorem Table.pacdeb (h : Table s a b c d e) : Table s a c d e b := h.sw1.sw2.sw3
theorem Table.pacebd (h : Table s a b c d e) : Table s a c e b d := h.sw1.sw3.sw2
theorem Table.pacedb (h : Table s a b c d e) : Table s a c e d b := h.sw1.sw3.sw2.sw3
theorem Table.padbce (h : Table s a b c d e) : Table s a d b c e := h.sw2.sw1
theorem Table.padbec (h : Table s a b c d e) : Table s a d b e c := h.sw2.sw1.sw3
theorem Table.padcbe (h : Table s a b c d e) : Table s a d c b e := h.sw2.sw1.sw2
theorem Table.padceb (h : Table s a b c d e) : Table s a d c e b := h.sw2.sw1.sw2.sw3
theorem Table.padebc (h : Table s a b c d e) : Table s a d e b c := h.sw2.sw1.sw3.sw2
theorem Table.padecb (h : Table s a b c d e) : Table s a d e c b := h.sw2.sw1.sw3.sw2.sw3
theorem Table.paebcd (h : Table s a b c d e) : Table s a e b c d := h.sw3.sw2.sw1
theorem Table.paebdc (h : Table s a b c d e) : Table s a e b d c := h.sw3.sw2.sw1.sw3
theorem Table.paecbd (h : Table s a b c d e) : Table s a e c b d := h.sw3.sw2.sw1.sw2
theorem Table.paecdb (h : Table s a b c d e) : Table s a e c d b := h.sw3.sw2.sw1.sw2.sw3
theorem Table.paedbc (h : Table s a b c d e) : Table s a e d b c := h.sw3.sw2.sw1.sw3.sw2
theorem Table.paedcb (h : Table s a b c d e) : Table s a e d c b := h.sw3.sw2.sw1.sw3.sw2.sw3
theorem Table.pbacde (h : Table s a b c d e) : Table s b a c d e := h.sw0
theorem Table.pbaced (h : Table s a b c d e) : Table s b a c e d := h.sw0.sw3
theorem Table.pbadce (h : Table s a b c d e) : Table s b a d c e := h.sw0.sw2
theorem Table.pbadec (h : Table s a b c d e) : Table s b a d e c := h.sw0.sw2.sw3
theorem Table.pbaecd (h : Table s a b c d e) : Table s b a e c d := h.sw0.sw3.sw2
theorem Table.pbaedc (h : Table s a b c d e) : Table s b a e d c := h.sw0.sw3.sw2.sw3
theorem Table.pbcade (h : Table s a b c d e) : Table s b c a d e := h.sw0.sw1
theorem Table.pbcaed (h : Table s a b c d e) : Table s b c a e d := h.sw0.sw1.sw3
theorem Table.pbcdae (h : Table s a b c d e) : Table s b c d a e := h.sw0.sw1.sw2
theorem Table.pbcdea (h : Table s a b c d e) : Table s b c d e a := h.sw0.sw1.sw2.sw3
theorem Table.pbcead (h : Table s a b c d e) : Table s b c e a d := h.sw0.sw1.sw3.sw2
theorem Table.pbceda (h : Table s a b c d e) : Table s b c e d a := h.sw0.sw1.sw3.sw2.sw3
theorem Table.pbdace (h : Table s a b c d e) : Table s b d a c e := h.sw0.sw2.sw1
theorem Table.pbdaec (h : Table s a b c d e) : Table s b d a e c := h.sw0.sw2.sw1.sw3
theorem Table.pbdcae (h : Table s a b c d e) : Table s b d c a e := h.sw0.sw2.sw1.sw2
theorem Table.pbdcea (h : Table s a b c d e) : Table s b d c e a := h.sw0.sw2.sw1.sw2.sw3
theorem Table.pbdeac (h : Table s a b c d e) : Table s b d e a c := h.sw0.sw2.sw1.sw3.sw2
theorem Table.pbdeca (h : Table s a b c d e) : Table s b d e c a := h.sw0.sw2.sw1.sw3.sw2.sw3
theorem Table.pbeacd (h : Table s a b c d e) : Table s b e a c d := h.sw0.sw3.sw2.sw1
theorem Table.pbeadc (h : Table s a b c d e) : Table s b e a d c := h.sw0.sw3.sw2.sw1.sw3
theorem Table.pbecad (h : Table s a b c d e) : Table s b e c a d := h.sw0.sw3.sw2.sw1.sw2
theorem Table.pbecda (h : Table s a b c d e) : Table s b e c d a := h.sw0.sw3.sw2.sw1.sw2.sw3
theorem Table.pbedac (h : Table s a b c d e) : Table s b e d a c := h.sw0.sw3.sw2.sw1.sw3.sw2
theorem Table.pbedca (h : Table s a b c d e) : Table s b e d c a := h.sw0.sw3.sw2.sw1.sw3.sw2.sw3
theorem Table.pcabde (h : Table s a b c d e) : Table s c a b d e := h.sw1.sw0
theorem Table.pcabed (h : Table s a b c d e) : Table s c a b e d := h.sw1.sw0.sw3
theorem Table.pcadbe (h : Table s a b c d e) : Table s c a d b e := h.sw1.sw0.sw2
theorem Table.pcadeb (h : Table s a b c d e) : Table s c a d e b := h.sw1.sw0.sw2.sw3
theorem Table.pcaebd (h : Table s a b c d e) : Table s c a e b d := h.sw1.sw0.sw3.sw2
theorem Table.pcaedb (h : Table s a b c d e) : Table s c a e d b := h.sw1.sw0.sw3.sw2.sw3
theorem Table.pcbade (h : Table s a b c d e) : Table s c b a d e := h.sw1.sw0.sw1
theorem Table.pcbaed (h : Table s a b c d e) : Table s c b a e d := h.sw1.sw0.sw1.sw3
theorem Table.pcbdae (h : Table s a b c d e) : Table s c b d a e := h.sw1.sw0.sw1.sw2
theorem Table.pcbdea (h : Table s a b c d e) : Table s c b d e a := h.sw1.sw0.sw1.sw2.sw3
theorem Table.pcbead (h : Table s a b c d e) : Table s c b e a d := h.sw1.sw0.sw1.sw3.sw2
theorem Table.pcbeda (h : Table s a b c d e) : Table s c b e d a := h.sw1.sw0.sw1.sw3.sw2.sw3
theorem Table.pcdabe (h : Table s a b c d e) : Table s c d a b e := h.sw1.sw0.sw2.sw1
theorem Table.pcdaeb (h : Table s a b c d e) : Table s c d a e b := h.sw1.sw0.sw2.sw1.sw3
theorem Table.pcdbae (h : Table s a b c d e) : Table s c d b a e := h.sw1.sw0.sw2.sw1.sw2
theorem Table.pcdbea (h : Table s a b c d e) : Table s c d b e a := h.sw1.sw0.sw2.sw1.sw2.sw3
theorem Table.pcdeab (h : Table s a b c d e) : Table s c d e a b := h.sw1.sw0.sw2.sw1.sw3.sw2
theorem Table.pcdeba (h : Table s a b c d e) : Table s c d e b a := h.sw1.sw0.sw2.sw1.sw3.sw2.sw3
theorem Table.pceabd (h : Table s a b c d e) : Table s c e a b d := h.sw1.sw0.sw3.sw2.sw1
theorem Table.pceadb (h : Table s a b c d e) : Table s c e a d b := h.sw1.sw0.sw3.sw2.sw1.sw3
theorem Table.pcebad (h : Table s a b c d e) : Table s c e b a d := h.sw1.sw0.sw3.sw2.sw1.sw2
theorem Table.pcebda (h : Table s a b c d e) : Table s c e b d a := h.sw1.sw0.sw3.sw2.sw1.sw2.sw3
theorem Table.pcedab (h : Table s a b c d e) : Table s c e d a b := h.sw1.sw0.sw3.sw2.sw1.sw3.sw2
theorem Table.pcedba (h : Table s a b c d e) : Table s c e d b a := h.sw1.sw0.sw3.sw2.sw1.sw3.sw2.sw3
theorem Table.pdabce (h : Table s a b c d e) : Table s d a b c e := h.sw2.sw1.sw0
theorem Table.pdabec (h : Table s a b c d e) : Table s d a b e c := h.sw2.sw1.sw0.sw3
theorem Table.pdacbe (h : Table s a b c d e) : Table s d a c b e := h.sw2.sw1.sw0.sw2
theorem Table.pdaceb (h : Table s a b c d e) : Table s d a c e b := h.sw2.sw1.sw0.sw2.sw3
theorem Table.pdaebc (h : Table s a b c d e) : Table s d a e b c := h.sw2.sw1.sw0.sw3.sw2
theorem Table.pdaecb (h : Table s a b c d e) : Table s d a e c b := h.sw2.sw1.sw0.sw3.sw2.sw3
theorem Table.pdbace (h : Table s a b c d e) : Table s d b a c e := h.sw2.sw1.sw0.sw1
theorem Table.pdbaec (h : Table s a b c d e) : Table s d b a e c := h.sw2.sw1.sw0.sw1.sw3
theorem Table.pdbcae (h : Table s a b c d e) : Table s d b c a e := h.sw2.sw1.sw0.sw1.sw2
theorem Table.pdbcea (h : Table s a b c d e) : Table s d b c e a := h.sw2.sw1.sw0.sw1.sw2.sw3
theorem Table.pdbeac (h : Table s a b c d e) : Table s d b e a c := h.sw2.sw1.sw0.sw1.sw3.sw2
theorem Table.pdbeca (h : Table s a b c d e) : Table s d b e c a := h.sw2.sw1.sw0.sw1.sw3.sw2.sw3
theorem Table.pdcabe (h : Table s a b c d e) : Table s d c a b e := h.sw2.sw1.sw0.sw2.sw1
theorem Table.pdcaeb (h : Table s a b c d e) : Table s d c a e b := h.sw2.sw1.sw0.sw2.sw1.sw3
theorem Table.pdcbae (h : Table s a b c d e) : Table s d c b a e := h.sw2.sw1.sw0.sw2.sw1.sw2
theorem Table.pdcbea (h : Table s a b c d e) : Table s d c b e a := h.sw2.sw1.sw0.sw2.sw1.sw2.sw3
theorem Table.pdceab (h : Table s a b c d e) : Table s d c e a b := h.sw2.sw1.sw0.sw2.sw1.sw3.sw2
theorem Table.pdceba (h : Table s a b c d e) : Table s d c e b a := h.sw2.sw1.sw0.sw2.sw1.sw3.sw2.sw3
theorem Table.pdeabc (h : Table s a b c d e) : Table s d e a b c := h.sw2.sw1.sw0.sw3.sw2.sw1
theorem Table.pdeacb (h : Table s a b c d e) : Table s d e a c b := h.sw2.sw1.sw0.sw3.sw2.sw1.sw3
theorem Table.pdebac (h : Table s a b c d e) : Table s d e b a c := h.sw2.sw1.sw0.sw3.sw2.sw1.sw2
theorem Table.pdebca (h : Table s a b c d e) : Table s d e b c a := h.sw2.sw1.sw0.sw3.sw2.sw1.sw2.sw3
theorem Table.pdecab (h : Table s a b c d e) : Table s d e c a b := h.sw2.sw1.sw0.sw3.sw2.sw1.sw3.sw2
theorem Table.pdecba (h : Table s a b c d e) : Table s d e c b a := h.sw2.sw1.sw0.sw3.sw2.sw1.sw3.sw2.sw3
theorem Table.peabcd (h : Table s a b c d e) : Table s e a b c d := h.sw3.sw2.sw1.sw0
theorem Table.peabdc (h : Table s a b c d e) : Table s e a b d c := h.sw3.sw2.sw1.sw0.sw3
theorem Table.peacbd (h : Table s a b c d e) : Table s e a c b d := h.sw3.sw2.sw1.sw0.sw2
theorem Table.peacdb (h : Table s a b c d e) : Table s e a c d b := h.sw3.sw2.sw1.sw0.sw2.sw3
theorem Table.peadbc (h : Table s a b c d e) : Table s e a d b c := h.sw3.sw2.sw1.sw0.sw3.sw2
theorem Table.peadcb (h : Table s a b c d e) : Table s e a d c b := h.sw3.sw2.sw1.sw0.sw3.sw2.sw3
theorem Table.pebacd (h : Table s a b c d e) : Table s e b a c d := h.sw3.sw2.sw1.sw0.sw1
theorem Table.pebadc (h : Table s a b c d e) : Table s e b a d c := h.sw3.sw2.sw1.sw0.sw1.sw3
theorem Table.pebcad (h : Table s a b c d e) : Table s e b c a d := h.sw3.sw2.sw1.sw0.sw1.sw2
theorem Table.pebcda (h : Table s a b c d e) : Table s e b c d a := h.sw3.sw2.sw1.sw0.sw1.sw2.sw3
theorem Table.pebdac (h : Table s a b c d e) : Table s e b d a c := h.sw3.sw2.sw1.sw0.sw1.sw3.sw2
theorem Table.pebdca (h : Table s a b c d e) : Table s e b d c a := h.sw3.sw2.sw1.sw0.sw1.sw3.sw2.sw3
theorem Table.pecabd (h : Table s a b c d e) : Table s e c a b d := h.sw3.sw2.sw1.sw0.sw2.sw1
theorem Table.pecadb (h : Table s a b c d e) : Table s e c a d b := h.sw3.sw2.sw1.sw0.sw2.sw1.sw3
theorem Table.pecbad (h : Table s a b c d e) : Table s e c b a d := h.sw3.sw2.sw1.sw0.sw2.sw1.sw2
theorem Table.pecbda (h : Table s a b c d e) : Table s e c b d a := h.sw3.sw2.sw1.sw0.sw2.sw1.sw2.sw3
theorem Table.pecdab (h : Table s a b c d e) : Table s e c d a b := h.sw3.sw2.sw1.sw0.sw2.sw1.sw3.sw2
theorem Table.pecdba (h : Table s a b c d e) : Table s e c d b a := h.sw3.sw2.sw1.sw0.sw2.sw1.sw3.sw2.sw3
theorem Table.pedabc (h : Table s a b c d e) : Table s e d a b c := h.sw3.sw2.sw1.sw0.sw3.sw2.sw1
theorem Table.pedacb (h : Table s a b c d e) : Table s e d a c b := h.sw3.sw2.sw1.sw0.sw3.sw2.sw1.sw3
theorem Table.pedbac (h : Table s a b c d e) : Table s e d b a c := h.sw3.sw2.sw1.sw0.sw3.sw2.sw1.sw2
theorem Table.pedbca (h : Table s a b c d e) : Table s e d b c a := h.sw3.sw2.sw1.sw0.sw3.sw2.sw1.sw2.sw3
theorem Table.pedcab (h : Table s a b c d e) : Table s e d c a b := h.sw3.sw2.sw1.sw0.sw3.sw2.sw1.sw3.sw2
theorem Table.pedcba (h : Table s a b c d e) : Table s e d c b a := h.sw3.sw2.sw1.sw0.sw3.sw2.sw1.sw3.sw2.sw3
theorem Table.test0 (h : Table s a b c d e) : Pair a b := h.pabcde.pair
theorem Table.test1 (h : Table s a b c d e) : Pair a c := h.pacbde.pair
theorem Table.test2 (h : Table s a b c d e) : Pair b c := h.pbcade.pair
theorem Table.test3 (h : Table s a b c d e) : Pair a d := h.padbce.pair
theorem Table.test4 (h : Table s a b c d e) : Pair b d := h.pbdace.pair
theorem Table.test5 (h : Table s a b c d e) : Pair c d := h.pcdabe.pair
theorem Table.test6 (h : Table s a b c d e) : Pair a e := h.paebcd.pair
theorem Table.test7 (h : Table s a b c d e) : Pair b e := h.pbeacd.pair
theorem Table.test8 (h : Table s a b c d e) : Pair c e := h.pceabd.pair
theorem Table.test9 (h : Table s a b c d e) : Pair d e := h.pdeabc.pair
end Five
