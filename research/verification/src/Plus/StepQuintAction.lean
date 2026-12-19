import Plus.StepQuintCorner
open Poly Junction Peel Few HalfNet
namespace Quint05
set_option maxHeartbeats 3000000
variable {s : Int} {a b c d e p q : Box}

theorem Ends.test0 (g : Ends s a b c d e) : Direct a b := low g.lo g.table.second g.table.test0
theorem Ends.test1 (g : Ends s a b c d e) : Direct a c := low g.lo g.table.third g.table.test1
theorem Ends.test2 (g : Ends s a b c d e) : Pair b c := g.table.test2
theorem Ends.test3 (g : Ends s a b c d e) : Direct a d := low g.lo g.table.fourth g.table.test3
theorem Ends.test4 (g : Ends s a b c d e) : Pair b d := g.table.test4
theorem Ends.test5 (g : Ends s a b c d e) : Pair c d := g.table.test5
theorem Ends.test6 (g : Ends s a b c d e) : Direct a e := low g.lo g.table.fifth g.table.test6
theorem Ends.test7 (g : Ends s a b c d e) : Direct b e := high g.table.wide g.hi g.table.second g.table.test7
theorem Ends.test8 (g : Ends s a b c d e) : Direct c e := high g.table.wide g.hi g.table.third g.table.test8
theorem Ends.test9 (g : Ends s a b c d e) : Direct d e := high g.table.wide g.hi g.table.fourth g.table.test9
theorem Ends.moveabcde (g : Ends s a b c d e) : Ends s a b c d e := ⟨g.table.pabcde,g.lo,g.hi⟩
theorem Ends.moveebcda (g : Ends s a b c d e) : Ends s (flipBox s e) (flipBox s b) (flipBox s c) (flipBox s d) (flipBox s a) := by
  have x := g.lo
  have y := g.hi
  refine ⟨g.table.pebcda.rev,?_,?_⟩ <;> simp only [flipBox,Arm05.half,turn,move] <;> omega
theorem Ends.moveabdce (g : Ends s a b c d e) : Ends s a b d c e := ⟨g.table.pabdce,g.lo,g.hi⟩
theorem Ends.moveebdca (g : Ends s a b c d e) : Ends s (flipBox s e) (flipBox s b) (flipBox s d) (flipBox s c) (flipBox s a) := by
  have x := g.lo
  have y := g.hi
  refine ⟨g.table.pebdca.rev,?_,?_⟩ <;> simp only [flipBox,Arm05.half,turn,move] <;> omega
theorem Ends.moveacbde (g : Ends s a b c d e) : Ends s a c b d e := ⟨g.table.pacbde,g.lo,g.hi⟩
theorem Ends.moveecbda (g : Ends s a b c d e) : Ends s (flipBox s e) (flipBox s c) (flipBox s b) (flipBox s d) (flipBox s a) := by
  have x := g.lo
  have y := g.hi
  refine ⟨g.table.pecbda.rev,?_,?_⟩ <;> simp only [flipBox,Arm05.half,turn,move] <;> omega
theorem Ends.moveacdbe (g : Ends s a b c d e) : Ends s a c d b e := ⟨g.table.pacdbe,g.lo,g.hi⟩
theorem Ends.moveecdba (g : Ends s a b c d e) : Ends s (flipBox s e) (flipBox s c) (flipBox s d) (flipBox s b) (flipBox s a) := by
  have x := g.lo
  have y := g.hi
  refine ⟨g.table.pecdba.rev,?_,?_⟩ <;> simp only [flipBox,Arm05.half,turn,move] <;> omega
theorem Ends.moveadbce (g : Ends s a b c d e) : Ends s a d b c e := ⟨g.table.padbce,g.lo,g.hi⟩
theorem Ends.moveedbca (g : Ends s a b c d e) : Ends s (flipBox s e) (flipBox s d) (flipBox s b) (flipBox s c) (flipBox s a) := by
  have x := g.lo
  have y := g.hi
  refine ⟨g.table.pedbca.rev,?_,?_⟩ <;> simp only [flipBox,Arm05.half,turn,move] <;> omega
theorem Ends.moveadcbe (g : Ends s a b c d e) : Ends s a d c b e := ⟨g.table.padcbe,g.lo,g.hi⟩
theorem Ends.moveedcba (g : Ends s a b c d e) : Ends s (flipBox s e) (flipBox s d) (flipBox s c) (flipBox s b) (flipBox s a) := by
  have x := g.lo
  have y := g.hi
  refine ⟨g.table.pedcba.rev,?_,?_⟩ <;> simp only [flipBox,Arm05.half,turn,move] <;> omega

end Quint05
