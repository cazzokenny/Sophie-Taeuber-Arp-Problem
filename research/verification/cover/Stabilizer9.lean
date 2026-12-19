import Stabilizer9Part0

open Motion94 Search74
namespace Stabilizer9

def cases := Stabilizer9Part0.rows
theorem count : cases.length=20 := Stabilizer9Part0.count
theorem sound : cases.all (test 9)=true := Stabilizer9Part0.sound
theorem excluded {X : Table} (h : X∈cases.map Witness.X) : Moves 9 X := retrieved sound h

#print axioms count
#print axioms excluded
end Stabilizer9
