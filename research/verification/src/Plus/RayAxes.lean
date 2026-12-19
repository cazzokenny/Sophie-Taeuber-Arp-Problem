import Plus.RayGlue
open Poly Junction Peel Few
namespace HalfNet
set_option maxHeartbeats 1700000
variable {s t : Int} {k : Nat} {ps : List Box}

def lineAt (d : Axis) (t : Int) (p : Box) := match d with
  | .xp => t≤p.a ∨ p.b≤t
  | .xn => t≤ -p.b ∨ -p.a≤t
  | .yp => t≤p.c ∨ p.d≤t
  | .yn => t≤ -p.d ∨ -p.c≤t
  | .zp => t≤p.e ∨ p.f≤t
  | .zn => t≤ -p.f ∨ -p.e≤t

def angle : Axis → Nat
  | .xp => 2 | .xn => 5 | .yp => 0 | .yn => 3 | .zp => 1 | .zn => 4

theorem turnsOK (n : Nat) : Action (fun p => turns p n) := by
  induction n with
  | zero =>
    exact ⟨fun _ => .refl _,fun _ m => m, fun t => ⟨t,fun _ => Iff.rfl⟩⟩
  | succ n ih =>
    have h := act ih rotate
    exact h

theorem noLine (g : Part s k (hex s) ps) (l : 3≤k) (u : k≤9) (d : Axis)
    (a : -s<t) (b : t<s) (h : ∀ p∈ps,lineAt d t p) : False := by
  have w := moved (turnsOK (angle d)) g
  have j : turns (hex s) (angle d)=hex s := by
    cases d <;> simp [turns,turn,angle,hex]
  rw [j] at w
  have bar : ∀ p∈ps.map (fun p => turns p (angle d)),t≤p.c ∨ p.d≤t := by
    intro p m
    obtain ⟨q,z,rfl⟩ := List.mem_map.mp m
    have := h q z
    cases d <;> simp only [turns,turn,angle,lineAt] at * <;> omega
  by_cases e : 0≤t
  · exact splitAt w l u e b bar
  have v := moved invertAction w
  rw [show invert (hex s)=hex s by simp [invert,hex,turn]] at v
  apply splitAt v l u (t:= -t) (by omega) (by omega)
  intro p m
  obtain ⟨q,z,rfl⟩ := List.mem_map.mp m
  have := bar q z
  simp only [invert,turn];omega
#print axioms noLine
end HalfNet
