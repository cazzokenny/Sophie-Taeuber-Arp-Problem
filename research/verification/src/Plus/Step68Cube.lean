import Std
namespace Frame68
set_option maxHeartbeats 1400000
structure Row (T : Type) where
  a : T
  b : T
  c : T
  d : T
  deriving DecidableEq
structure Cube (T : Type) where
  l : Row T
  r : Row T
  deriving DecidableEq

-- Two rows of four vertices. The only missing bipartite edges
-- are between equally indexed entries.
def Row.entries {T : Type} (r : Row T) := [r.a,r.b,r.c,r.d]
def Row.flat (r : Row Nat) := r.a==r.b && r.b==r.c && r.c==r.d
def rows := [0,1,2].flatMap fun a => [0,1,2].flatMap fun b =>
  [0,1,2].flatMap fun c => [0,1,2].map fun d => Row.mk a b c d

def allowed (r : Row Nat) := r.a<3 ∧ r.b<3 ∧ r.c<3 ∧ r.d<3
def options (a b c : Nat) := [0,1,2].filter (fun d => d != a && d != b && d != c)
def across (l : Row Nat) :=
  (options l.b l.c l.d).flatMap fun a => (options l.a l.c l.d).flatMap fun b =>
  (options l.a l.b l.d).flatMap fun c => (options l.a l.b l.c).map fun d =>
    Cube.mk l ⟨a,b,c,d⟩
def colourings := rows.flatMap across

def proper (z : Cube Nat) := allowed z.l ∧ allowed z.r ∧
    z.r.a≠z.l.b ∧ z.r.a≠z.l.c ∧ z.r.a≠z.l.d ∧
    z.r.b≠z.l.a ∧ z.r.b≠z.l.c ∧ z.r.b≠z.l.d ∧
    z.r.c≠z.l.a ∧ z.r.c≠z.l.b ∧ z.r.c≠z.l.d ∧
    z.r.d≠z.l.a ∧ z.r.d≠z.l.b ∧ z.r.d≠z.l.c

theorem small (a : Nat) : a∈[0,1,2] ↔ a<3 := by simp;omega
theorem allRows (l : Row Nat) : l∈rows ↔ allowed l := by
  cases l
  simp only [rows,List.mem_flatMap,List.mem_map,small,Row.mk.injEq,allowed]
  grind
theorem choice (x a b c : Nat) : x∈options a b c ↔ x<3 ∧ x≠a ∧ x≠b ∧ x≠c := by
  simp only [options,List.mem_filter,small,Bool.and_eq_true,bne_iff_ne];grind

theorem exhaustive (z : Cube Nat) : z∈colourings ↔ proper z := by
  obtain ⟨l,⟨a,b,c,d⟩⟩ := z
  simp only [colourings,List.mem_flatMap,allRows,across,List.mem_map,choice,
    Cube.mk.injEq,Row.mk.injEq,proper,allowed]
  constructor
  · rintro ⟨r,h,x,u,y,v,z,w,t,g,rfl,rfl,rfl,rfl,rfl⟩;grind
  intro h;exact ⟨l,by grind,a,by grind,b,by grind,c,by grind,d,by grind,rfl,rfl,rfl,rfl,rfl⟩

def up (a b : Nat) : Int := if (b+3-a)%3=1 then 1 else -1
def heights (z : Cube Nat) : Cube Int :=
  let p := z.l
  let q := z.r
  let f := up p.a q.b
  let g := up p.a q.c
  let h := up p.a q.d
  let b := g-up p.b q.c
  ⟨⟨0,b,f-up p.c q.b,f-up p.d q.b⟩,⟨b+up p.b q.a,f,g,h⟩⟩

def consistent (z : Cube Nat) :=
  let p := z.l
  let q := z.r
  let l := (heights z).l
  let r := (heights z).r
  let ok := fun a b x y => y-x==up a b
  ok p.a q.b l.a r.b && ok p.a q.c l.a r.c && ok p.a q.d l.a r.d &&
  ok p.b q.a l.b r.a && ok p.b q.c l.b r.c && ok p.b q.d l.b r.d &&
  ok p.c q.a l.c r.a && ok p.c q.b l.c r.b && ok p.c q.d l.c r.d &&
  ok p.d q.a l.d r.a && ok p.d q.b l.d r.b && ok p.d q.c l.d r.c

def span (z : Cube Nat) :=
  let u := (heights z).l.entries ++ (heights z).r.entries
  (u.foldl max 0-u.foldl min 0).toNat
def traps (z : Cube Nat) : Nat :=
  let l := z.l
  let r := z.r
  let t := fun a b c d : Nat => if a=b ∧ c=d then 0 else 1
  t l.a l.b r.c r.d+t l.a l.c r.b r.d+t l.a l.d r.b r.c+
  t l.b l.c r.a r.d+t l.b l.d r.a r.c+t l.c l.d r.a r.b

def distances (a b : Row Int) :=
  let check := fun m v x y z w r s : Int =>
    v==m+3 && x==m+2 && y==m+2 && z==m+2 && w==m+1 && r==m+1 && s==m+1
  check a.a b.a a.b a.c a.d b.b b.c b.d ||
  check a.b b.b a.a a.c a.d b.a b.c b.d ||
  check a.c b.c a.a a.b a.d b.a b.b b.d ||
  check a.d b.d a.a a.b a.c b.a b.b b.c

def control (z : Cube Nat) :=
  let h := heights z
  consistent z && (if span z≤2 then (z.l.flat || z.r.flat)
    else span z==3 && !(z.l.flat || z.r.flat) &&
      (distances h.l h.r || distances h.r h.l))
def count (a b : Nat) :=
  (colourings.filter (fun z => span z==a && traps z==b)).length
end Frame68
