import CheckRefinement
import Wide13865
open Pack104 Sparse97
namespace SevenControls
set_option maxHeartbeats 1000000000
set_option maxRecDepth 131072
noncomputable section
def tests (e : Entry) (p : Plan) : List Bool :=
  match p.rules,p.stages with
  | r::rs,m::ms =>
    [L105.check e p,
     L105.check {e with strict := [1]} p,
     L105.check {e with projection := 99} p,
     L105.check e {p with layout := {p.layout with labels := 0}},
     L105.check e {p with layout := {p.layout with bits := 0}},
     L105.check e {p with initial := []},
     L105.check e {p with rules := {r with factor := 0}::rs},
     L105.check e {p with stages := ms},
     L105.check e {p with stages := {m with denominator := 0}::ms},
     L105.check e {p with stages := {m with multiplier := m.multiplier+1}::ms}]
  | _,_ => []

def observed := (parseEntry Proposals.Eight13865.record).map
   (fun e => tests e Proposals.Eight13865.instructions)

theorem expected :
    observed = some [true,false,false,false,false,false,false,false,false,false] :=
  by decide +kernel
#print axioms expected
end
end SevenControls
