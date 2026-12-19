import Stabilizer7Part0
import Stabilizer7Part1
import Stabilizer7Part2

open Motion94 Search74
namespace Stabilizer7

def cases := Stabilizer7Part0.rows ++ Stabilizer7Part1.rows ++ Stabilizer7Part2.rows
theorem count : cases.length=115 := by
  simp only [cases,List.length_append,Stabilizer7Part0.count,Stabilizer7Part1.count,Stabilizer7Part2.count]
theorem sound : cases.all (test 7)=true := by
  simp only [cases,List.all_append,Stabilizer7Part0.sound,Stabilizer7Part1.sound,Stabilizer7Part2.sound]
  rfl
theorem excluded {X : Table} (h : X∈cases.map Witness.X) : Moves 7 X := retrieved sound h

#print axioms count
#print axioms excluded
end Stabilizer7
