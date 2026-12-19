import Words

/- 1. Patterns -/
open Polygon72
namespace Search74

abbrev Arc := Nat × Nat
structure Pick where
  a : Nat
  b : Nat
  g : Int
  d : Int
  deriving DecidableEq, Repr

abbrev Row := List Pick
abbrev Table := List Row

def legs (first a : Nat) : Word → List Arc
  | [] => [(a,first)]
  | b::l => (a,b)::legs first b l

def edges : Word → List Arc
  | [] => []
  | a::l => legs a a l

def choices : List Int := [1,2,3]
def axes : List Int := [0,1,2,3,4,5]

/-- Walk around a junction from the ray preceding its first tile. -/
def paths : List Arc → Int → Int → List Row
  | [],_,rest => if rest=0 then [[]] else []
  | (a,b)::l,prev,rest =>
    choices.flatMap fun g =>
      let d := (prev+g)%6
      if g≤rest then (paths l d (rest-g)).map (⟨a,b,g,d⟩::·) else []

def menu (w : Word) : List Row :=
  axes.flatMap fun d => paths (edges w) d 6

def rimSide (r : Nat) (e : Pick) : Bool := decide (e.a<r ∧ e.b=(e.a+1)%r)
def reversePair (e f : Pick) : Bool := decide (e.a=f.b ∧ e.b=f.a)

/-- A bounded walk suffices. A shorter limit can only retain more tables. -/
def reaches (r : Nat) (X : Table) (d : Int) : Nat → Row → Bool
  | 0,u => u.any fun e => e.d==d && rimSide r e
  | t+1,u => u.any fun e => e.d==d && (rimSide r e ||
      X.any fun z => z.any (reversePair e) && reaches r X d t z)

def permitted (r : Nat) (X : Table) (n : Nat) (u : Row) : Bool :=
  axes.all fun d => !(reaches r X d n u &&
    (reaches r X ((d+3)%6) n u ||
      (reaches r X ((d+2)%6) n u && reaches r X ((d+4)%6) n u)))

def consistent (X : Table) (u : Row) : Bool :=
  u.all fun e => X.all fun z => z.all fun f =>
    !reversePair e f || (f.d==(e.d+3)%6)

def turn (e : Pick) := 3-e.g
def sharp (e : Pick) : Int := if 0<turn e then 1 else 0

def atTile (F : Pick → Int) (i : Nat) (u : Row) : Int :=
  (u.map (fun e => if e.a=i then F e else 0)).sum

def used (F : Pick → Int) (X : Table) (i : Nat) : Int :=
  (X.map (atTile F i)).sum

def viable (r k : Nat) (rest : MapWords) (X : Table) : Bool :=
  (List.range k).all fun i =>
    let t := used turn X i
    if i<r then decide (t≤4) else
    let free : Int := (rest.filter (fun w => w.contains i)).length
    decide (t≤6 ∧ 6≤t+2*free ∧ 4≤used sharp X i+free)

def allowed (r : Nat) (X : Table) :=
  X.all (permitted r X X.length)

def pinned (anchor : Arc) (u : Row) : Bool :=
  u.all (fun e => decide ((e.a,e.b)=anchor → e.d=0))

def prepare (r : Nat) (anchor : Arc) (w : Word) : List Row :=
  (menu w).filter (fun u => pinned anchor u && permitted r [] 0 u)

def sweep (r k : Nat) (anchor : Arc) : MapWords → Table → List Table
  | [],X => if allowed r X then [X] else []
  | w::ws,X =>
    (prepare r anchor w).flatMap fun u =>
      if consistent X u && viable r k ws (u::X) then sweep r k anchor ws (u::X)
      else []

/-- Pin any one directed side, keeping every unquotiented table.
The junction order is arbitrary. Returned rows run in reverse visit order. -/
def enumerate (r k : Nat) (anchor : Arc) (ws : MapWords) : List Table :=
  sweep r k anchor ws []

/-- Precompute junction menus once per disk, outside the recursion. -/
def cached (r k : Nat) : MapWords → List (List Row) → Table → List Table
  | [],_,X => if allowed r X then [X] else []
  | _::_,[],_ => []
  | _::ws,choices0::menus,X =>
    choices0.flatMap fun u =>
      if consistent X u && viable r k ws (u::X) then cached r k ws menus (u::X)
      else []

def fast (r k : Nat) (anchor : Arc) (ws : MapWords) : List Table :=
  cached r k ws (ws.map (prepare r anchor)) []

theorem cacheEq (r k : Nat) (anchor : Arc) (ws : MapWords) (X : Table) :
    cached r k ws (ws.map (prepare r anchor)) X=sweep r k anchor ws X := by
  induction ws generalizing X with
  | nil => simp [cached,sweep]
  | cons w ws ih => simp only [List.map_cons,cached,sweep,ih]

theorem fastEq (r k : Nat) (anchor : Arc) (ws : MapWords) :
    fast r k anchor ws=enumerate r k anchor ws := cacheEq _ _ _ _ _

end Search74
