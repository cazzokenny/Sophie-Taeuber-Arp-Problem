import GridProjection

open Search74 Linear78

def oneStep (w : Int) : List Int → Option (Step × List Int)
  | 0::i::d::xs => some (.inside i.toNat d,xs)
  | 1::a::b::xs => some (.length a.toNat b.toNat,xs)
  | 2::a::b::xs => some (.equation a.toNat b.toNat (w<0),xs)
  | 3::a::xs => some (.rim a.toNat,xs)
  | 4::a::d::xs => some (.width a.toNat d,xs)
  | 5::i::a::b::c::d::e::f::t::u::xs => some (.cut i.toNat ⟨a,b,c,d,e,f⟩ t u,xs)
  | _ => none

def decode : Nat → List Int → Option Proof
  | 0,[] => some []
  | 0,_ => none
  | _+1,[] => none
  | n+1,w::xs => do
    let (j,l) ← oneStep w xs
    if w≤0 then
      match j with
      | .equation .. => pure ()
      | _ => failure
    return (w.natAbs,j)::(← decode n l)

def parseProof (s : String) : Option Proof := do
  let a::xs ← (s.trimAscii.toString.splitOn " ").mapM String.toInt? | none
  decode a.toNat xs

def mixedUsed (p : Proof) := p.any fun q =>
  match q.2 with
  | .cut .. => true
  | _ => false

def encodeRow (u : Row) : String :=
  String.ofList (u.map (fun p => Char.ofNat (48+p.g.toNat))) ++
  String.ofList (u.map (fun p => Char.ofNat (48+p.d.toNat)))
