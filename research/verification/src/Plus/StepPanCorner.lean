import Plus.StepPanNames
open Poly Junction Peel Few HalfNet 
namespace Pan04
set_option maxHeartbeats 5000000
variable {s : Int} {a b c d e p q r : Box} {ps qs : List Box}

def Direct (p q : Box) := R 0 p q ∨ R 1 p q ∨ R 2 p q
def Toward (p q : Box) := R 0 p q ∨ R 1 p q ∨ R 5 p q
def Tips (p q : Box) := R 0 p q ∨ R 1 p q
structure Ends (s : Int) (a b c d e : Box) : Prop where
  table : Table s a b c d e
  lo : a.a=0 ∧ a.c=0 ∧ a.e=0
  hi : e.b=2*s ∧ e.c=0 ∧ e.f=2*s

theorem low (i : a.a=0 ∧ a.c=0 ∧ a.e=0)
    (v : Tile s b) (x : Pair a b) : Direct a b := by
  have j := v.inside;have k := v.ok
  simp only [Pair,Direct,R,Box.ok] at *;omega

theorem high (i : e.b=2*s ∧ e.c=0 ∧ e.f=2*s)
    (v : Tile s a) (x : Pair a e) : Toward a e := by
  have j := v.inside;have k := v.ok
  simp only [Pair,Toward,R,Box.ok] at *;omega

theorem tips (g : Ends s a b c d e) : Tips a e := by
  have u := g.table.test6
  have x := g.table.first.ok
  have y := g.table.fifth.ok
  have k := g.lo
  have h := g.hi
  have := g.table.pos
  simp only [Pair,Tips,R,Box.ok] at *;omega

/-- A tile incident to both tips would leave a forbidden horizontal cut. -/
theorem corners (g0 : Case s 5 ps) (bad : ¬required s 5 ps) :
    ∃ a b c d e, Ends s a b c d e := by
  have g := g0.part
  have z := g0.pos
  have n := g0.len
  obtain ⟨a,i,A⟩ := (Quad05.webOf g).cover ⟨0,0,0,by decide,by decide⟩
    (by simp only [U,Box.has];omega)
  obtain ⟨e,j,E⟩ := (Quad05.webOf g).cover ⟨2*s-1,0,2*s-1,by omega,by omega⟩
    (by simp only [U,Box.has];omega)
  have a0 := coordinates (g.ok a i) (subset g i)
  have e0 := coordinates (g.ok e j) (subset g j)
  simp only [U,Box.has] at a0 e0 A E

  have ne : e≠a := by
    intro r
    subst e
    have t := g.ok _ i
    have o := Quad05.proper g z (by omega) i
    have upper : a.d<s := by
      apply Classical.byContradiction;intro h;apply o
      cases a;simp only [U,Box.mk.injEq,Box.ok] at *;omega
    apply g0.noYbar (y:=a.d) (by simp only [Box.ok] at t;omega) upper
    intro p m
    by_cases y : a=p
    · subst p;left;omega
    have D := Few.separate (g.ok _ i) (g.ok _ m) (by
      intro b u v
      have c := g.cover b
      have w := either i m y u v
      rw [c] at w;unfold Box.ind at w;grind)
    have H := coordinates (g.ok p m) (subset g m)
    have O := g.ok _ m
    simp only [Few.Before,Box.ok,U] at *;omega
  have v := List.perm_cons_erase i
  have r := List.perm_cons_erase ((List.mem_erase_of_ne ne).mpr j)
  have m := v.trans (List.Perm.cons _ r)
  generalize (ps.erase a).erase e=t at m
  have len := m.length_eq
  match t with
  | [b,c,d] =>
    have f : ps.Perm [a,b,c,d,e] :=
      m.trans (.cons a (List.perm_middle (l₁:=[b,c,d]) (l₂:=[]) (a:=e)).symm)
    have h : ¬required s 5 [a,b,c,d,e] := by
      rintro ⟨w,y,p,m,r⟩;exact bad ⟨w,y,p,f.mem_iff.mpr m,r⟩
    exact ⟨a,b,c,d,e,⟨z,relabel g f,h⟩,by omega,by omega⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp [n] at len
theorem splitA (h : Direct a b)
    (i : R 0 a b → False) (j : R 1 a b → False) (k : R 2 a b → False) : False :=
  h.elim i (fun e => e.elim j k)
theorem splitB (h : Pair a b)
    (i : R 0 a b → False) (j : R 1 a b → False) (k : R 2 a b → False)
    (l : R 3 a b → False) (m : R 4 a b → False) (n : R 5 a b → False) : False := by
  rcases h with t|t|t|t|t|t
  · exact i t
  · exact j t
  · exact k t
  · exact l t
  · exact m t
  exact n t

theorem splitC (h : Toward a b)
    (i : R 0 a b → False) (j : R 1 a b → False) (k : R 5 a b → False) : False :=
  h.elim i (fun e => e.elim j k)
theorem splitD (h : Tips a b) (i : R 0 a b → False) (j : R 1 a b → False) : False :=
  h.elim i j

end Pan04
