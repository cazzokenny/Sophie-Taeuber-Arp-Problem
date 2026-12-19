import OrderedKey
import Branches
open Polygon72 Batch79

namespace Canon92
/-- The arithmetic in this file depends only on finite lists. In the
proof files it agrees definitionally with the earlier disk search. -/
def place (π : Word) (i : Nat) := π.idxOf i

def admissible (r k : Nat) (π : Word) : Bool :=
  π.isPerm (List.range k) && (List.range k).all fun i =>
    decide ((i<r ↔ place π i<r) ∧
      (i<r → place π ((i+1)%r)=(place π i+1)%r))

def picks : Nat → Word → List Word
  | 0,_ => [[]]
  | n+1,pool => pool.flatMap fun x =>
      (picks n (pool.erase x)).map (x::·)

def orders (r k : Nat) := (picks k (List.range k)).filter (admissible r k)

def bestImage (k : Nat) (perms : List Word) (A : MapWords) :=
  favorite id (form (place (List.range k)) A) (perms.map fun p => form (place p) A)

def key (r k : Nat) (A : MapWords) := bestImage k (orders r k) A

def usable (r k : Nat) (A : MapWords) : Bool :=
  decide ((k=7 → 5≤r) ∧ 4≤A.length ∧
    (A.length=4 → k<9 ∧ r=k) ∧
    (r:Int)+(A.map (fun w => max 0 ((w.length:Int)-4))).sum≤2*(A.length:Int) ∧
    (A.map (fun w => (w.length:Int))).sum=2*((A.length:Int)+k-1)-r)

def source (r k : Nat) :=
  ((candidates r k).filter (usable r k)).filter (fun A => decide (5≤A.length))

def coalesce : List MapWords → List MapWords
  | [] => []
  | [a] => [a]
  | a::b::l => if a==b then coalesce (b::l) else a :: coalesce (b::l)

def ordered (U : List MapWords) := U.mergeSort (fun a b => decide (a≤b))
def compact (U : List MapWords) := coalesce (ordered U)
def firstPass (r k : Nat) := compact ((source r k).map (form id))
def secondPass (k : Nat) (P : List Word) (U : List MapWords) := compact (U.map (bestImage k P))
def domain (r k : Nat) := secondPass k (orders r k) (firstPass r k)

/-- A catalogue can suggest a preferred ordering of the same words.
Only entries with correct parameters and labels may be used. -/
def eligible (r k : Nat) (z : Disk) : Bool :=
  z.r==r && z.k==k && (words z).all fun w => w.all fun i => decide (i<k)

abbrev Index := List (MapWords × Disk)
def indexBy (r k : Nat) (P : List Word) (seeds : List Disk) : Index :=
  (seeds.filter (eligible r k)).map fun z => (bestImage k P (words z),z)

def unpackKey (r k : Nat) (t : MapWords) : Disk :=
  let w := t.headD []
  ⟨r,k,(w.headD 0,w.tail.headD 0),w,t.tail⟩

def choose (r k : Nat) (d : Index) (t : MapWords) : Disk :=
  match d.find? (fun x => x.1==t) with
  | some x => x.2
  | none => unpackKey r k t

def group (r k : Nat) (seeds : List Disk) :=
  let P := orders r k
  let d := indexBy r k P seeds
  (secondPass k P (firstPass r k)).map (choose r k d)

def catalog (k : Nat) (seeds : List Disk) :=
  (List.range (k+1)).flatMap fun r => if 4≤r then group r k seeds else []

end Canon92
