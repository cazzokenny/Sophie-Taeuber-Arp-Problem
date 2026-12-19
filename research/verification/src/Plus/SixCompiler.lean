import Lean
/-!
Emit ordinary theorems for the finite decision tree. The command only builds
expressions for theorem application and lambda abstraction. The kernel checks
every type and proof. The generator has no authority to declare a new premise.

A row gives the name, 15-character word, split edge, and one-based direction
and intermediate vertex for a forced transitive edge (both zero for a split).
Each child gives a previously checked name, its pattern, a permutation and a
dihedral transformation. Positions are ordered by larger endpoint, then smaller.
-/
namespace SixEmit
open Lean Elab Command
def edges : Array (Nat × Nat) :=
  #[(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5)]
def edge (a b : Nat) := let j := max a b; j*(j-1)/2 + min a b
def nm (s : String) : Name := .str `SixTiles s
def con (s : String) := mkConst (nm s)
def tab (s : String) := mkConst (.str `SixTiles.Table s)
def vertices : Array String := #["first","second","third","fourth","fifth","sixth"]
def values (w : String) (zero : Nat) : Array Nat :=
  w.toList.toArray.map fun c => c.toNat-zero

def boxes (n : Nat) := (Array.range 6).map (fun i => mkBVar (n+6-i))
def appTab (key : String) (n : Nat) :=
  mkApp (mkAppN (mkApp (tab key) (mkBVar (n+7))) (boxes n)) (mkBVar n)
def lit (j d : Nat) (v : Array Expr) :=
  let (a,b) := edges[j]!
  mkApp3 (con "R") (mkRawNatLit d) v[a]! v[b]!
def transform (f : Bool) (r : Nat) (x : Expr) :=
  let start := if f then mkApp (mkConst `Poly.mirror) x else x
  let k := if f then (r+4)%6 else (6-r)%6
  (List.range k).foldl (fun a _ => mkApp (mkConst `Poly.turn) a) start

def child (fields : Array String) (atPos n : Nat) (hyps : Array Expr) : Expr := Id.run do
  let key := fields[atPos]!
  let w := fields[atPos+1]!.toList.toArray
  let perm := fields[atPos+2]!
  let p := values perm 'a'.toNat
  let op := fields[atPos+3]!
  let flip := op.startsWith "f"
  let r := (values op '0'.toNat)[1]!
  let v := boxes n
  let side := mkBVar (n+7)
  let order := p.map (fun i => v[i]!)
  let moved := order.map (transform flip r)
  let g := mkApp (mkAppN (mkApp (tab op) side) order) (appTab ("p"++perm) n)
  let leaf := key.startsWith "res" || key == "unk0"
  let fn := if leaf then mkConst (.str `SixTiles.Residue key) else con key
  let mut result := mkApp (mkAppN (mkApp fn side) moved) g
  for j in [:15] do
    if w[j]! != '.' then
      let (i,h) := edges[j]!
      let d := w[j]!.toNat-'0'.toNat
      let id := edge p[i]! p[h]!
      let arg := mkApp3 (con ("pass"++op++"_"++toString d)) order[i]! order[h]! hyps[id]!
      result := mkApp result arg
  if !leaf && !key.startsWith "branch" then
    result := mkApp2 (con "discharge") side result
  return result

def node (fields : Array String) : Expr × Expr := Id.run do
  let w := fields[1]!.toList.toArray
  let j := fields[2]!.toNat!
  let dd := fields[3]!.toNat!
  let mid := fields[4]!.toNat!
  let (a,b) := edges[j]!
  let ids := (Array.range 15).filter (fun i => w[i]! != '.')
  let n := ids.size
  let v := boxes n
  let s := mkBVar (n+7)
  let mut h := Array.replicate 15 (mkBVar 0)
  for i in [:n] do h := h.set! ids[i]! (mkBVar (n-1-i))
  let mut body := mkApp (con "Residue") s
  let mut val := body
  if dd == 0 then
    val := mkApp4 (con "splitCase") s v[a]! v[b]! (appTab ("test"++toString j) n)
    let hs := h.map fun z => z.liftLooseBVars 0 1
    for d in [:6] do
      let y := child fields (5+4*d) (n+1) (hs.set! j (mkBVar 0))
      val := mkApp val (mkLambda `step .default (lit j d v) y)
  else
    let k := mid-1
    let y := mkAppN (con "follow") #[s,v[a]!,v[k]!,v[b]!,mkRawNatLit (dd-1),
      h[edge a k]!,h[edge k b]!,appTab vertices[k]! n]
    val := child fields 5 n (h.set! j y)
  for t in [:n] do
    let i := n-1-t
    let z := ids[i]!
    let ty := lit z (w[z]!.toNat-'0'.toNat) (boxes i)
    body := mkForall `h .default ty body
    val := mkLambda `h .default ty val
  let g := mkAppN (mkApp (con "Table") (mkBVar 6)) ((Array.range 6).map fun i => mkBVar (5-i))
  body := mkForall `g .default g body
  val := mkLambda `g .default g val
  for i in [:6] do
    let name := (#[`a,`b,`c,`d,`e,`f] : Array Name)[5-i]!
    body := mkForall name .implicit (mkConst `Poly.Box) body
    val := mkLambda name .implicit (mkConst `Poly.Box) val
  return (mkForall `s .implicit (mkConst `Int) body,mkLambda `s .implicit (mkConst `Int) val)

elab "six_node " text:str : command => do
  let fields := (text.getString.splitOn " ").toArray
  let (type,value) := node fields
  liftCoreM do
    addDecl (.thmDecl {name := nm fields[0]!, levelParams := [], type, value})
end SixEmit
