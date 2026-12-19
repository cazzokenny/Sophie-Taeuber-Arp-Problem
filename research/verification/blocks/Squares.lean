import Subsystem
open Sparse97
namespace Pack104
set_option maxHeartbeats 1900000

structure Square where
  target : Target
  form : List Int
  factor : Int
  constant : Int

def squareOK (r : Square) :=
 let n := r.target.dimension
 let l := affine (List.range n) r.form
 Prime98.test 5 [-r.constant,0,1] &&
 decide (add (times l l) (const (-r.constant))=
    scale r.factor [] (join (indexed n r.target.selected)))

theorem squareBan {r : Square} (w : squareOK r=true) :
    bans r.target.dimension r.target.selected := by
  intro x h
  let z := val x (affine (List.range r.target.dimension) r.form)
  simp only [squareOK,Bool.and_eq_true,decide_eq_true_eq] at w
  have u := congrArg (val x) w.2
  simp only [addValue,timesValue,constValue,scaleValue,joinZero h] at u
  apply Prime98.impossible w.1 z
  simp only [Five.val,Rat.intCast_zero,Rat.intCast_one,z]
  grind

theorem squareFamily {l : List Square} (h : l.all squareOK=true) :
    Verified (l.map Square.target) := by
  intro t m
  obtain ⟨r,u,rfl⟩ := List.mem_map.mp m
  exact squareBan (List.all_eq_true.mp h r u)

#print axioms squareFamily
end Pack104
