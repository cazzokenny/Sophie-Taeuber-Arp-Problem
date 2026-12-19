import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP201000 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((((8*(k:Int))*(x^2))+(((16*(k:Int))*x)*y))+((24*(w.center:Int))*(y^2))),
    ((((-8*(k:Int))*x)*y)+((24*(w.center:Int))*(y^2))),
    (((((96*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 56*(k:Int)^2 + 96*(k:Int)*(w.right:Int) + 48*(k:Int)*(w.top:Int))*(x^2))*(y^2))+(((48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((72*(w.center:Int)^2)*((y^2)^2)))⟩
private def eP201001 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-4*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y)),
    (((8*(k:Int))*x)*y),
    (((-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 32*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2))⟩
private def eP201002 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((8*(k:Int))*(x^2)),
    (((8*(k:Int))*(x^2))+(((-16*(k:Int))*x)*y)),
    ((((8*(k:Int)^2)*((x^2)^2))+(((-16*(k:Int)^2)*((x^2)*x))*y))+(((48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eP201003 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(1),
    (2),
    (0),
    ((((4*(k:Int))*x)*y)+((12*(w.center:Int))*(y^2))),
    ((((4*(k:Int))*x)*y)+((12*(w.center:Int))*(y^2))),
    (((((-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)*(x^2))*(y^2))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((36*(w.center:Int)^2)*((y^2)^2)))⟩

def packetP20100 (k : Nat) (w : Five) : Packet :=
  let p0 := sqP px
  let p1 := prodP (pc (-4*(k:Int))) p0
  let p2 := prodP (pc (-4*(k:Int))) px
  let p3 := prodP p2 py
  let p4 := plus p1 p3
  let p5 := prodP (pc (-8*(k:Int))) px
  let p6 := prodP p5 py
  let p7 := sqP py
  let p8 := prodP (pc (24*(w.center:Int))) p7
  let p9 := plus p6 p8
  let p10 := prodP p4 p9
  let p11 := prodP (pc (8*(k:Int))) px
  let p12 := prodP p11 py
  let p13 := prodP (pc (8*(k:Int))) p0
  let p14 := prodP (pc (16*(k:Int))) px
  let p15 := prodP p14 py
  let p16 := plus p13 p15
  let p17 := plus p16 p8
  let p18 := minus p12 p17
  let p19 := prodP p18 p12
  let p20 := plus p10 p19
  let p21 := prodP (pc (-16*(k:Int))) px
  let p22 := prodP p21 py
  let p23 := plus p13 p22
  let p24 := prodP p9 p23
  let p25 := minus p20 p24
  let p26 := prodP (pc (96*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 56*(k:Int)^2 + 96*(k:Int)*(w.right:Int) + 48*(k:Int)*(w.top:Int))) p0
  let p27 := prodP p26 p7
  let p28 := prodP (pc (48*(w.center:Int)*(k:Int))) px
  let p29 := prodP p7 py
  let p30 := prodP p28 p29
  let p31 := plus p27 p30
  let p32 := sqP p7
  let p33 := prodP (pc (72*(w.center:Int)^2)) p32
  let p34 := plus p31 p33
  let p35 := prodP (pc (-2)) p34
  let p36 := minus p25 p35
  let p37 := prodP p13 p34
  let p38 := minus p23 p4
  let p39 := prodP (pc (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 32*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) p0
  let p40 := prodP p39 p7
  let p41 := prodP p38 p40
  let p42 := plus p37 p41
  let p43 := sqP p0
  let p44 := prodP (pc (8*(k:Int)^2)) p43
  let p45 := prodP p0 px
  let p46 := prodP (pc (-16*(k:Int)^2)) p45
  let p47 := prodP p46 py
  let p48 := plus p44 p47
  let p49 := prodP (pc (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) p0
  let p50 := prodP p49 p7
  let p51 := plus p48 p50
  let p52 := prodP p12 p51
  let p53 := minus p42 p52
  let p54 := prodP p36 p53
  let p55 := prodP p4 p34
  let p56 := prodP p18 p40
  let p57 := plus p55 p56
  let p58 := prodP p9 p51
  let p59 := minus p57 p58
  let p60 := prodP p13 p9
  let p61 := prodP p38 p12
  let p62 := plus p60 p61
  let p63 := prodP p12 p23
  let p64 := minus p62 p63
  let p65 := prodP (pc (-2)) p40
  let p66 := minus p64 p65
  let p67 := prodP p59 p66
  let p68 := minus p54 p67
  let p69 := sqP p68
  let p70 := prodP (pc (1)) p69
  let p71 := prodP (pc (2)) p68
  let p72 := prodP p13 p17
  let p73 := prodP p38 p4
  let p74 := plus p72 p73
  let p75 := prodP p12 p13
  let p76 := minus p74 p75
  let p77 := prodP (pc (-2)) p51
  let p78 := plus p76 p77
  let p79 := prodP p59 p78
  let p80 := prodP p4 p17
  let p81 := prodP p18 p4
  let p82 := plus p80 p81
  let p83 := prodP p9 p13
  let p84 := minus p82 p83
  let p85 := plus p84 p65
  let p86 := prodP p85 p53
  let p87 := minus p79 p86
  let p88 := prodP p71 p87
  let p89 := plus p70 p88
  let p90 := sqP p87
  let p91 := prodP (pc (0)) p90
  let p92 := plus p89 p91
  let p93 := prodP (pc (4*(k:Int))) px
  let p94 := prodP p93 py
  let p95 := prodP (pc (12*(w.center:Int))) p7
  let p96 := plus p94 p95
  let p97 := prodP p96 p68
  let p98 := prodP p96 p87
  let p99 := plus p97 p98
  let p100 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)) p0
  let p101 := prodP p100 p7
  let p102 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p103 := prodP p102 p29
  let p104 := plus p101 p103
  let p105 := prodP (pc (36*(w.center:Int)^2)) p32
  let p106 := plus p104 p105
  let p107 := prodP p85 p66
  let p108 := prodP p36 p78
  let p109 := minus p107 p108
  let p110 := prodP p106 p109
  let p111 := plus p99 p110
  let p112 := prodP p111 p109
  let p113 := plus p92 p112
  p113

theorem projectP20100 (k : Nat) (w : Five) :
    Projected k w P2 ⟨false,true,false,false⟩ 20 (packetP20100 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP201000 k w x y).at3 X Y 1*1=(-2)*X^2 := by
    simp [eP201000,Line.at3] <;> grind
  have h1 : (eP201001 k w x y).at3 X Y 1*1=(-2)*X*Y := by
    simp [eP201001,Line.at3] <;> grind
  have h2 : (eP201002 k w x y).at3 X Y 1*1=(-2)*Y^2 := by
    simp [eP201002,Line.at3] <;> grind
  have h3 : (eP201003 k w x y).at3 X Y 1=0 := by
    simp [eP201003,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tq (tx x y)
  have b1 := tm (tc x y (-4*(k:Int))) b0
  have b2 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b3 := tm b2 (ty x y)
  have b4 := ta b1 b3
  have b5 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b6 := tm b5 (ty x y)
  have b7 := tq (ty x y)
  have b8 := tm (tc x y (24*(w.center:Int))) b7
  have b9 := ta b6 b8
  have b10 := tm b4 b9
  have b11 := tm (tc x y (8*(k:Int))) (tx x y)
  have b12 := tm b11 (ty x y)
  have b13 := tm (tc x y (8*(k:Int))) b0
  have b14 := tm (tc x y (16*(k:Int))) (tx x y)
  have b15 := tm b14 (ty x y)
  have b16 := ta b13 b15
  have b17 := ta b16 b8
  have b18 := ts b12 b17
  have b19 := tm b18 b12
  have b20 := ta b10 b19
  have b21 := tm (tc x y (-16*(k:Int))) (tx x y)
  have b22 := tm b21 (ty x y)
  have b23 := ta b13 b22
  have b24 := tm b9 b23
  have b25 := ts b20 b24
  have b26 := tm (tc x y (96*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 56*(k:Int)^2 + 96*(k:Int)*(w.right:Int) + 48*(k:Int)*(w.top:Int))) b0
  have b27 := tm b26 b7
  have b28 := tm (tc x y (48*(w.center:Int)*(k:Int))) (tx x y)
  have b29 := tm b7 (ty x y)
  have b30 := tm b28 b29
  have b31 := ta b27 b30
  have b32 := tq b7
  have b33 := tm (tc x y (72*(w.center:Int)^2)) b32
  have b34 := ta b31 b33
  have b35 := tm (tc x y (-2)) b34
  have b36 := ts b25 b35
  have b37 := tm b13 b34
  have b38 := ts b23 b4
  have b39 := tm (tc x y (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 32*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) b0
  have b40 := tm b39 b7
  have b41 := tm b38 b40
  have b42 := ta b37 b41
  have b43 := tq b0
  have b44 := tm (tc x y (8*(k:Int)^2)) b43
  have b45 := tm b0 (tx x y)
  have b46 := tm (tc x y (-16*(k:Int)^2)) b45
  have b47 := tm b46 (ty x y)
  have b48 := ta b44 b47
  have b49 := tm (tc x y (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) b0
  have b50 := tm b49 b7
  have b51 := ta b48 b50
  have b52 := tm b12 b51
  have b53 := ts b42 b52
  have b54 := tm b36 b53
  have b55 := tm b4 b34
  have b56 := tm b18 b40
  have b57 := ta b55 b56
  have b58 := tm b9 b51
  have b59 := ts b57 b58
  have b60 := tm b13 b9
  have b61 := tm b38 b12
  have b62 := ta b60 b61
  have b63 := tm b12 b23
  have b64 := ts b62 b63
  have b65 := tm (tc x y (-2)) b40
  have b66 := ts b64 b65
  have b67 := tm b59 b66
  have b68 := ts b54 b67
  have b69 := tq b68
  have b70 := tm (tc x y (1)) b69
  have b71 := tm (tc x y (2)) b68
  have b72 := tm b13 b17
  have b73 := tm b38 b4
  have b74 := ta b72 b73
  have b75 := tm b12 b13
  have b76 := ts b74 b75
  have b77 := tm (tc x y (-2)) b51
  have b78 := ta b76 b77
  have b79 := tm b59 b78
  have b80 := tm b4 b17
  have b81 := tm b18 b4
  have b82 := ta b80 b81
  have b83 := tm b9 b13
  have b84 := ts b82 b83
  have b85 := ta b84 b65
  have b86 := tm b85 b53
  have b87 := ts b79 b86
  have b88 := tm b71 b87
  have b89 := ta b70 b88
  have b90 := tq b87
  have b91 := tm (tc x y (0)) b90
  have b92 := ta b89 b91
  have b93 := tm (tc x y (4*(k:Int))) (tx x y)
  have b94 := tm b93 (ty x y)
  have b95 := tm (tc x y (12*(w.center:Int))) b7
  have b96 := ta b94 b95
  have b97 := tm b96 b68
  have b98 := tm b96 b87
  have b99 := ta b97 b98
  have b100 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)) b0
  have b101 := tm b100 b7
  have b102 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b103 := tm b102 b29
  have b104 := ta b101 b103
  have b105 := tm (tc x y (36*(w.center:Int)^2)) b32
  have b106 := ta b104 b105
  have b107 := tm b85 b66
  have b108 := tm b36 b78
  have b109 := ts b107 b108
  have b110 := tm b106 b109
  have b111 := ta b99 b110
  have b112 := tm b111 b109
  have b113 := ta b92 b112
  rw [← root]
  exact b113
#print axioms projectP20100

end Gate66
