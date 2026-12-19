import Plus.StepLawScan
open Poly Gaps05
namespace Local05
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

structure Ticket where
  a : Int
  b : Int
  c : Int
  slot : Nat
  deriving DecidableEq

def pack (x y s : Int) (m : Nat) : Ticket :=
  ⟨s*x,s*y,(if x%2=y%2 then 2 else 1)*(if (x%3=0 ↔ y%3=0) then 3 else 1),m⟩

def deck : List Ticket := [1,2,3,6].flatMap fun x =>
  [1,2,3,6].flatMap fun y => [1,-1].flatMap fun s =>
    [0,1,2,3].map (pack x y s)

def attach (a : Int) (m n p : Nat) := if m=n ∨ m=3 then a*p else a
def Ticket.d (t : Ticket) (p : Nat) := attach t.a t.slot 0 p
def Ticket.e (t : Ticket) (p : Nat) := attach t.b t.slot 1 p
def Ticket.f (t : Ticket) (p : Nat) := attach t.c t.slot 2 p

def norm (x : Int) := if x=4 then (1:Int) else if x= -4 then -1 else x
def good (r : Nat) (x a : Int) := sign r (norm x)==sign r a
def testP (r : Nat) (i j : Int) (t : Ticket) :=
  if t.slot=0 then good r i t.b && good r (i+j) t.c
  else if t.slot=1 then good r (-i) t.a && good r j t.c
  else if t.slot=2 then good r (-(i+j)) t.a && good r (-j) t.b
  else sign r t.a==sign r t.b && sign r t.a==sign r t.c

def pole2 (d e f i j : Int) :=
  (d%2==0 && e%2==0 && f%2==0) &&
  ((d%16==e%16 && d%16==f%16) ||
   ((d+4*i)%16==e%16 && (d+4*(i+j))%16==f%16))

def pole3 (d e f : Int) := d%3==0 && d%9==e%9 && d%9==f%9

def keep (r : Nat) (i j : Int) (t : Ticket) :=
  let d := t.d r
  let e := t.e r
  let f := t.f r
  testP r i j t && (pole3 d e f || scan at3 9 d e f i j) &&
    (pole2 d e f i j || scan at2 128 d e f i j)
def winners (r : Nat) (i j : Int) := deck.filter (keep r i j)

theorem deckSize : deck.length=128 := by decide +kernel
theorem noDup : deck.Nodup := by decide +kernel
theorem shape {t : Ticket} (h : t∈deck) :
    t.a∈classes ∧ t.b∈classes ∧ t.c∈classes ∧ t.slot≤3 := by
  have v : ∀ u ∈ deck, u.a∈classes ∧ u.b∈classes ∧ u.c∈classes ∧ u.slot≤3 := by
    decide +kernel
  exact v _ h
end Local05
