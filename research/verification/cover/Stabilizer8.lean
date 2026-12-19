import Stabilizer8Part0
import Stabilizer8Part1
import Stabilizer8Part2
import Stabilizer8Part3
import Stabilizer8Part4
import Stabilizer8Part5

open Motion94 Search74
namespace Stabilizer8

def cases := Stabilizer8Part0.rows ++ Stabilizer8Part1.rows ++ Stabilizer8Part2.rows ++ Stabilizer8Part3.rows ++ Stabilizer8Part4.rows ++ Stabilizer8Part5.rows
theorem count : cases.length=268 := by
  simp only [cases,List.length_append,Stabilizer8Part0.count,Stabilizer8Part1.count,Stabilizer8Part2.count,Stabilizer8Part3.count,Stabilizer8Part4.count,Stabilizer8Part5.count]
theorem sound : cases.all (test 8)=true := by
  simp only [cases,List.all_append,Stabilizer8Part0.sound,Stabilizer8Part1.sound,Stabilizer8Part2.sound,Stabilizer8Part3.sound,Stabilizer8Part4.sound,Stabilizer8Part5.sound]
  rfl
theorem excluded {X : Table} (h : X∈cases.map Witness.X) : Moves 8 X := retrieved sound h

#print axioms count
#print axioms excluded
end Stabilizer8
