import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP110100 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((((16*(k:Int))*x)*y)+((24*(w.center:Int))*(y^2))),
    ((24*(w.center:Int))*(y^2)),
    (((((48*(w.center:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int) + 48*(k:Int)*(w.top:Int))*(x^2))*(y^2))+(((48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((72*(w.center:Int)^2)*((y^2)^2)))⟩
private def eP110101 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-4*(k:Int))*x)*y),
    (((4*(k:Int))*x)*y),
    (((-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 16*(k:Int)^2 - 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2))⟩
private def eP110102 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((8*(k:Int))*(x^2)),
    (((8*(k:Int))*(x^2))+(((-16*(k:Int))*x)*y)),
    ((((8*(k:Int)^2)*((x^2)^2))+(((-16*(k:Int)^2)*((x^2)*x))*y))+(((48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eP110103 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(1),
    (2),
    (0),
    ((((4*(k:Int))*x)*y)+((12*(w.center:Int))*(y^2))),
    ((((4*(k:Int))*x)*y)+((12*(w.center:Int))*(y^2))),
    (((((-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)*(x^2))*(y^2))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((36*(w.center:Int)^2)*((y^2)^2)))⟩

def packetP11010 (k : Nat) (w : Five) : Packet :=
  let p0 := prodP (pc (-4*(k:Int))) px
  let p1 := prodP p0 py
  let p2 := sqP py
  let p3 := prodP (pc (24*(w.center:Int))) p2
  let p4 := prodP p1 p3
  let p5 := prodP (pc (4*(k:Int))) px
  let p6 := prodP p5 py
  let p7 := prodP (pc (16*(k:Int))) px
  let p8 := prodP p7 py
  let p9 := plus p8 p3
  let p10 := minus p6 p9
  let p11 := prodP p10 p6
  let p12 := plus p4 p11
  let p13 := sqP px
  let p14 := prodP (pc (8*(k:Int))) p13
  let p15 := prodP (pc (-16*(k:Int))) px
  let p16 := prodP p15 py
  let p17 := plus p14 p16
  let p18 := prodP p3 p17
  let p19 := minus p12 p18
  let p20 := prodP (pc (48*(w.center:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int) + 48*(k:Int)*(w.top:Int))) p13
  let p21 := prodP p20 p2
  let p22 := prodP (pc (48*(w.center:Int)*(k:Int))) px
  let p23 := prodP p2 py
  let p24 := prodP p22 p23
  let p25 := plus p21 p24
  let p26 := sqP p2
  let p27 := prodP (pc (72*(w.center:Int)^2)) p26
  let p28 := plus p25 p27
  let p29 := prodP (pc (-2)) p28
  let p30 := minus p19 p29
  let p31 := prodP p14 p28
  let p32 := minus p17 p1
  let p33 := prodP (pc (-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 16*(k:Int)^2 - 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) p13
  let p34 := prodP p33 p2
  let p35 := prodP p32 p34
  let p36 := plus p31 p35
  let p37 := sqP p13
  let p38 := prodP (pc (8*(k:Int)^2)) p37
  let p39 := prodP p13 px
  let p40 := prodP (pc (-16*(k:Int)^2)) p39
  let p41 := prodP p40 py
  let p42 := plus p38 p41
  let p43 := prodP (pc (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) p13
  let p44 := prodP p43 p2
  let p45 := plus p42 p44
  let p46 := prodP p6 p45
  let p47 := minus p36 p46
  let p48 := prodP p30 p47
  let p49 := prodP p1 p28
  let p50 := prodP p10 p34
  let p51 := plus p49 p50
  let p52 := prodP p3 p45
  let p53 := minus p51 p52
  let p54 := prodP p14 p3
  let p55 := prodP p32 p6
  let p56 := plus p54 p55
  let p57 := prodP p6 p17
  let p58 := minus p56 p57
  let p59 := prodP (pc (-2)) p34
  let p60 := minus p58 p59
  let p61 := prodP p53 p60
  let p62 := minus p48 p61
  let p63 := sqP p62
  let p64 := prodP (pc (1)) p63
  let p65 := prodP (pc (2)) p62
  let p66 := prodP p14 p9
  let p67 := prodP p32 p1
  let p68 := plus p66 p67
  let p69 := prodP p6 p14
  let p70 := minus p68 p69
  let p71 := prodP (pc (-2)) p45
  let p72 := plus p70 p71
  let p73 := prodP p53 p72
  let p74 := prodP p1 p9
  let p75 := prodP p10 p1
  let p76 := plus p74 p75
  let p77 := prodP p3 p14
  let p78 := minus p76 p77
  let p79 := plus p78 p59
  let p80 := prodP p79 p47
  let p81 := minus p73 p80
  let p82 := prodP p65 p81
  let p83 := plus p64 p82
  let p84 := sqP p81
  let p85 := prodP (pc (0)) p84
  let p86 := plus p83 p85
  let p87 := prodP (pc (12*(w.center:Int))) p2
  let p88 := plus p6 p87
  let p89 := prodP p88 p62
  let p90 := prodP p88 p81
  let p91 := plus p89 p90
  let p92 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)) p13
  let p93 := prodP p92 p2
  let p94 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p95 := prodP p94 p23
  let p96 := plus p93 p95
  let p97 := prodP (pc (36*(w.center:Int)^2)) p26
  let p98 := plus p96 p97
  let p99 := prodP p79 p60
  let p100 := prodP p30 p72
  let p101 := minus p99 p100
  let p102 := prodP p98 p101
  let p103 := plus p91 p102
  let p104 := prodP p103 p101
  let p105 := plus p86 p104
  p105

theorem projectP11010 (k : Nat) (w : Five) :
    Projected k w P1 ⟨true,false,true,false⟩ 20 (packetP11010 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP110100 k w x y).at3 X Y 1*1=(-2)*X^2 := by
    simp [eP110100,Line.at3] <;> grind
  have h1 : (eP110101 k w x y).at3 X Y 1*1=(-2)*X*Y := by
    simp [eP110101,Line.at3] <;> grind
  have h2 : (eP110102 k w x y).at3 X Y 1*1=(-2)*Y^2 := by
    simp [eP110102,Line.at3] <;> grind
  have h3 : (eP110103 k w x y).at3 X Y 1=0 := by
    simp [eP110103,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b1 := tm b0 (ty x y)
  have b2 := tq (ty x y)
  have b3 := tm (tc x y (24*(w.center:Int))) b2
  have b4 := tm b1 b3
  have b5 := tm (tc x y (4*(k:Int))) (tx x y)
  have b6 := tm b5 (ty x y)
  have b7 := tm (tc x y (16*(k:Int))) (tx x y)
  have b8 := tm b7 (ty x y)
  have b9 := ta b8 b3
  have b10 := ts b6 b9
  have b11 := tm b10 b6
  have b12 := ta b4 b11
  have b13 := tq (tx x y)
  have b14 := tm (tc x y (8*(k:Int))) b13
  have b15 := tm (tc x y (-16*(k:Int))) (tx x y)
  have b16 := tm b15 (ty x y)
  have b17 := ta b14 b16
  have b18 := tm b3 b17
  have b19 := ts b12 b18
  have b20 := tm (tc x y (48*(w.center:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int) + 48*(k:Int)*(w.top:Int))) b13
  have b21 := tm b20 b2
  have b22 := tm (tc x y (48*(w.center:Int)*(k:Int))) (tx x y)
  have b23 := tm b2 (ty x y)
  have b24 := tm b22 b23
  have b25 := ta b21 b24
  have b26 := tq b2
  have b27 := tm (tc x y (72*(w.center:Int)^2)) b26
  have b28 := ta b25 b27
  have b29 := tm (tc x y (-2)) b28
  have b30 := ts b19 b29
  have b31 := tm b14 b28
  have b32 := ts b17 b1
  have b33 := tm (tc x y (-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 16*(k:Int)^2 - 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) b13
  have b34 := tm b33 b2
  have b35 := tm b32 b34
  have b36 := ta b31 b35
  have b37 := tq b13
  have b38 := tm (tc x y (8*(k:Int)^2)) b37
  have b39 := tm b13 (tx x y)
  have b40 := tm (tc x y (-16*(k:Int)^2)) b39
  have b41 := tm b40 (ty x y)
  have b42 := ta b38 b41
  have b43 := tm (tc x y (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) b13
  have b44 := tm b43 b2
  have b45 := ta b42 b44
  have b46 := tm b6 b45
  have b47 := ts b36 b46
  have b48 := tm b30 b47
  have b49 := tm b1 b28
  have b50 := tm b10 b34
  have b51 := ta b49 b50
  have b52 := tm b3 b45
  have b53 := ts b51 b52
  have b54 := tm b14 b3
  have b55 := tm b32 b6
  have b56 := ta b54 b55
  have b57 := tm b6 b17
  have b58 := ts b56 b57
  have b59 := tm (tc x y (-2)) b34
  have b60 := ts b58 b59
  have b61 := tm b53 b60
  have b62 := ts b48 b61
  have b63 := tq b62
  have b64 := tm (tc x y (1)) b63
  have b65 := tm (tc x y (2)) b62
  have b66 := tm b14 b9
  have b67 := tm b32 b1
  have b68 := ta b66 b67
  have b69 := tm b6 b14
  have b70 := ts b68 b69
  have b71 := tm (tc x y (-2)) b45
  have b72 := ta b70 b71
  have b73 := tm b53 b72
  have b74 := tm b1 b9
  have b75 := tm b10 b1
  have b76 := ta b74 b75
  have b77 := tm b3 b14
  have b78 := ts b76 b77
  have b79 := ta b78 b59
  have b80 := tm b79 b47
  have b81 := ts b73 b80
  have b82 := tm b65 b81
  have b83 := ta b64 b82
  have b84 := tq b81
  have b85 := tm (tc x y (0)) b84
  have b86 := ta b83 b85
  have b87 := tm (tc x y (12*(w.center:Int))) b2
  have b88 := ta b6 b87
  have b89 := tm b88 b62
  have b90 := tm b88 b81
  have b91 := ta b89 b90
  have b92 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)) b13
  have b93 := tm b92 b2
  have b94 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b95 := tm b94 b23
  have b96 := ta b93 b95
  have b97 := tm (tc x y (36*(w.center:Int)^2)) b26
  have b98 := ta b96 b97
  have b99 := tm b79 b60
  have b100 := tm b30 b72
  have b101 := ts b99 b100
  have b102 := tm b98 b101
  have b103 := ta b91 b102
  have b104 := tm b103 b101
  have b105 := ta b86 b104
  rw [← root]
  exact b105
#print axioms projectP11010

end Gate66
