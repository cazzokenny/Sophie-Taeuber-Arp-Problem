import Plus.NarBuild
open Poly
namespace Narrow
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

def prime : Nat := 119989756886297
def D : Int := 4*prime
theorem prime_ok : IsPrime prime := Thin.Cert.primeP

structure Row where
  k : Int
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int
  skip : Int
  lower : Int
  deriving DecidableEq

def rows : List Row :=
  [⟨254744,311622606557067,248020306178775,141416332194840,97491271505700,48346682443392,12227712,924,113096681324498518981600⟩,
   ⟨289779,234704691834315,203938764847335,176929050324792,169812682528188,125264599688664,13909392,714,99443663635757178918180⟩,
   ⟨716677,331663816941435,321093647800071,292616121219312,240954356478480,28305505318200,34400496,116,40245144730128315932292⟩,
   ⟨833152,308563778990379,232902636832839,180529127682192,113559935449680,51405551655456,39991296,86,34789457663407577114112⟩,
   ⟨1198076,314639775703443,305972305201503,252384545052864,71689714274784,45329581216920,57507648,41,24151150459179603648096⟩,
   ⟨1575863,292228990639011,271722199147713,252554319136890,228224411924574,67740393482016,75641424,24,18908741825611064931100⟩,
   ⟨1657303,346046867410707,227612729511921,104954607469818,28508579873286,13922522574000,79550544,21,17499625797009899575208⟩,
   ⟨1692338,269128952687955,183531188180481,140467325599770,100829990895774,90840439819272,81232224,20,17057310915913135760424⟩]

def Row.depths (r : Row) := [r.a,r.b,r.c,r.d,r.e,r.f]
def Row.triples (r : Row) :=
  [(r.f,r.a,r.b),(r.a,r.b,r.c),(r.b,r.c,r.d),
   (r.c,r.d,r.e),(r.d,r.e,r.f),(r.e,r.f,r.a)]

def twice (a b c : Int) : Int :=
  b*(2*D+3*b-2*a-2*c)-(max (b-a) 0)^2-(max (b-c) 0)^2

/-- A row carries all six doubled-area tests, the remaining positive
    central weight, the primitive first coordinate and the two scale bounds. -/
def Valid (r : Row) :=
  3<r.k ∧ 24*r.k^2<prime ∧
  r.a<D ∧ r.b<r.a ∧ r.c<r.b ∧ r.d<r.c ∧ r.e<r.d ∧ r.f<r.e ∧
  r.f=48*r.k ∧ 2*D+4*r.f-2*r.a-2*r.e=2*(prime+24*r.k) ∧
  r.a.natAbs.gcd D.natAbs=1 ∧
  (r.triples.all (fun (a,b,c) => decide (0<D+b-a-c ∧ 0<twice a b c ∧
    (prime*twice a b c)%(6*D^2)=0)))=true ∧
  (r.triples.map (fun (a,b,c) => twice a b c)).sum<6*D^2 ∧
  prime*twice r.e r.f r.a=6*D^2*r.k ∧
  2*r.k^2*r.skip<prime ∧ prime<2*r.k^2*(r.skip+1) ∧
  r.lower=4*prime*r.k*(r.skip+1) ∧ 17057310915913135760424≤r.lower ∧
  122266682512971371872≤4*prime*r.k

instance (r : Row) : Decidable (Valid r) := by unfold Valid;infer_instance

theorem checked : rows.length=8 ∧ (rows.map Row.k).Nodup ∧
    rows.all (fun r => decide (Valid r))=true := by decide +kernel

theorem checkedRow {r : Row} (h : r∈rows) : Valid r :=
  of_decide_eq_true (List.all_eq_true.mp checked.2.2 r h)

theorem attained : (∃r∈rows, 4*prime*r.k=122266682512971371872) ∧
    (∃r∈rows, r.lower=17057310915913135760424) := by
  exact ⟨⟨rows[0]'(by decide),by decide,by decide⟩,⟨rows[7]'(by decide),by decide,by decide⟩⟩
end Narrow
