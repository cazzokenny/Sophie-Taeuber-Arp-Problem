import Lean
/-!
Reconstruct the proof by cases from the supplied rows. A row records its
hypotheses and the next comparison. Each child specifies an earlier theorem,
its word, a relabelling, a reflection bit and paths for transitivity. The
command constructs ordinary proof terms and submits them to the kernel.
-/
namespace PanEmit
open Lean Elab Command
def edges : Array (Nat × Nat) :=
  #[(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4)]
def edge (a b : Nat) := let j := max a b; j*(j-1)/2 + min a b
def nm (s : String) : Name := .str `Pan04 s
def con (s : String) := mkConst (nm s)
def tab (s : String) := mkConst (.str `Pan04.Table s)
def vertices : Array String := #["first","second","third","fourth","fifth"]
def values (w : String) (base : Nat) : Array Nat :=
  w.toList.toArray.map fun c => c.toNat-base

def boxes (n : Nat) := (Array.range 5).map (fun i => mkBVar (n+5-i))
def appEnd (key : String) (n : Nat) :=
  mkApp (mkAppN (mkApp (mkConst (.str `Pan04.Ends key)) (mkBVar (n+6))) (boxes n)) (mkBVar n)
def appTab (key : String) (n : Nat) :=
  mkApp (mkAppN (mkApp (tab key) (mkBVar (n+6))) (boxes n)) (appEnd "table" n)
def lit (j d : Nat) (v : Array Expr) :=
  let (a,b) := edges[j]!
  mkApp3 (con "R") (mkRawNatLit d) v[a]! v[b]!
def child (fields : Array String) (atPos n : Nat) (hyps : Array Expr) : Expr := Id.run do
  let key := fields[atPos]!
  let w := fields[atPos+1]!.toList.toArray
  let perm := fields[atPos+2]!
  let p := values perm 'a'.toNat
  let flip := fields[atPos+3]! == "1"
  let paths := (fields[atPos+4]!.splitOn ",").toArray
  let v := boxes n
  let side := mkBVar (n+6)
  let order := p.map (fun i => v[i]!)
  let moved := if flip then order.map (fun x => mkApp2 (con "flipBox") side x) else order
  let g := if key.startsWith "branch" then appEnd ("move"++perm) n
    else if flip then mkApp (mkAppN (mkApp (tab "rev") side) order) (appTab ("p"++perm) n)
    else appTab ("p"++perm) n
  let fn := mkConst ((key.splitOn ".").foldl Name.str `Pan04)
  let mut result := mkApp (mkAppN (mkApp fn side) moved) g
  for j in [:10] do
    if w[j]! != '.' then
      let (i,h) := edges[j]!
      let d0 := w[j]!.toNat-'0'.toNat
      let d := mkRawNatLit (if flip then (10-d0)%6 else d0)
      let a := p[i]!
      let b := p[h]!
      let path := if paths.size == 1 || paths[j]! == "_" then #[] else values paths[j]! 'a'.toNat
      let chain := path.push b
      let mut arg := hyps[edge a chain[0]!]!
      for t in [:path.size] do
        let k := chain[t]!
        let l := chain[t+1]!
        arg := mkAppN (con "follow") #[side,v[a]!,v[k]!,v[l]!,d,arg,hyps[edge k l]!,appTab vertices[k]! n]
      if flip then arg := mkAppN (con "pass") #[v[a]!,v[b]!,side,mkRawNatLit d0,arg]
      result := mkApp result arg
  return result

def node (fields : Array String) : Expr × Expr := Id.run do
  let w := fields[1]!.toList.toArray
  let j := fields[2]!.toNat!
  let (a,b) := edges[j]!
  let ids := (Array.range 10).filter (fun i => w[i]! != '.')
  let n := ids.size
  let v := boxes n
  let mut h := Array.replicate 10 (mkBVar 0)
  for i in [:n] do h := h.set! ids[i]! (mkBVar (n-1-i))
  let mut body := mkConst `False
  let direct := a == 0 || b == 4
  let mut val := mkApp3 (con (if j==6 then "splitD" else if j>6 then "splitC" else if direct then "splitA" else "splitB")) v[a]! v[b]! (appEnd ("test"++toString j) n)
  let hs := h.map fun z => z.liftLooseBVars 0 1
  for t in [:(if j==6 then 2 else if direct then 3 else 6)] do
    let d := if j>6 && t==2 then 5 else t
    let y := child fields (3+5*t) (n+1) (hs.set! j (mkBVar 0))
    val := mkApp val (mkLambda `step .default (lit j d v) y)
  for t in [:n] do
    let i := n-1-t
    let z := ids[i]!
    let ty := lit z (w[z]!.toNat-'0'.toNat) (boxes i)
    body := mkForall `h .default ty body
    val := mkLambda `h .default ty val
  let g := mkAppN (mkApp (con "Ends") (mkBVar 5)) ((Array.range 5).map fun i => mkBVar (4-i))
  body := mkForall `g .default g body
  val := mkLambda `g .default g val
  for i in [:5] do
    let name := (#[`a,`b,`c,`d,`e] : Array Name)[4-i]!
    body := mkForall name .implicit (mkConst `Poly.Box) body
    val := mkLambda name .implicit (mkConst `Poly.Box) val
  return (mkForall `s .implicit (mkConst `Int) body,mkLambda `s .implicit (mkConst `Int) val)

elab "pan_node " text:str : command => do
  let fields := (text.getString.splitOn " ").toArray
  let (type,value) := node fields
  liftCoreM do
    addDecl (.thmDecl {name := nm fields[0]!, levelParams := [], type, value})
end PanEmit
