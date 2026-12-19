import SignTree
import Wire
open Linear78 Search74 Sparse97
namespace Chart99
abbrev Tape := List Int
abbrev Reader (α : Type) := Tape → Option (α × Tape)
def readN {α : Type} (f : Reader α) : Nat → Reader (List α)
 | 0,L => some ([],L)
 | n+1,L => do
   let (t,M) ← f L
   let (r,R) ← readN f n M
   return (t::r,R)

def vector : Reader Tape
 | n::L => listN n.toNat L
 | _ => none
def readRay : Reader Ray
 | j::a::l => some ((j.toNat,a),l)
 | _ => none
def readPair : Reader (Nat × Nat)
 | i::j::l => some ((i.toNat,j.toNat),l)
 | _ => none

def readData : Reader MapData
 | f::g::l => do
   let (r,u) ← readN readRay f.toNat l
   let (p,t) ← readN readPair g.toNat u
   let m := f.toNat+g.toNat
   let (w,s) ← blocks m m t
   return (⟨r,p,w⟩,s)
 | _ => none

def readChoice : Reader Choice
 | b::l => do
   let (a,r) ← vector l
   return ((b==1,a.map Int.toNat),r)
 | _ => none

def readFace : Reader Face
 | i::l => do
   let (a,r) ← readN readChoice 6 l
   return (⟨i.toNat,a⟩,r)
 | _ => none

def readBound : Reader Bound
 | w::l => do
   let (a,r) ← vector l
   let n::t := a | none
   let b ← _root_.decode n.toNat t
   return (⟨b,w.toNat⟩,r)
 | _ => none

def readTree : Nat → Reader Tree
 | 0,_ => none
 | _+1,0::i::p::k::l => do
   let (f,R) ← readN readFace k.toNat l
   return (.leaf ⟨i.toNat,p.toNat,f⟩,R)
 | n+1,1::l => do
   let (j,M) ← readRay l
   let (b,R) ← readBound M
   let (t,u) ← readTree n R
   return (.forced j b t,u)
 | n+1,2::l => do
   let (j,M) ← readRay l
   let (a,r) ← readTree n M
   let (b,t) ← readTree n r
   return (.split j a b,t)
 | _+1,3::l => do
   let (b,R) ← readBound l
   return (.cut b,R)
 | _,_ => none

def decodeTrace (l : Tape) : Option (MapData × Tree) := do
 let (d,L) ← readData l
 let (t,[]) ← readTree 18 L | none
 return (d,t)

/-- The strings are only a storage format. The actual code passed to
the theorem is the reconstructed table. -/
def readRows : List (List Arc) → List Int → Table → Option Table
 | [],[],a => some a
 | [],_::_,_ => none
 | w::ws,l,a => do
   let (g,m) ← listN w.length l
   let (ds,t) ← listN w.length m
   let q := w.zipWith (fun e z => Pick.mk e.1 e.2 z.1 z.2) (g.zip ds)
   readRows ws t (q::a)
def table (ws : List String) (c : String) : Option Table :=
  readRows (ws.map fun w => edges (w.toList.map fun a => a.toNat-48))
    (c.toList.map fun a => (a.toNat:Int)-48) []
end Chart99
