import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP110000 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (2),
    (0),
    (((4*(k:Int))*x)*y),
    ((((4*(k:Int))*x)*y)+((12*(w.center:Int))*(y^2))),
    ((((-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)*(x^2))*(y^2))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eP110001 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (0),
    (-1),
    ((-4*(k:Int))*(x^2)),
    (((-4*(k:Int))*(x^2))+(((8*(k:Int))*x)*y)),
    ((((-4*(k:Int)^2)*((x^2)^2))+(((8*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eP110002 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((8*(k:Int))*x)*y),
    ((12*(w.center:Int))*(y^2)),
    ((((24*(w.center:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int) + 24*(k:Int)*(w.top:Int))*(x^2))*(y^2))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetP11000 (k : Nat) (w : Five) : Packet :=
  let p0 := plus (pc (0)) (pc (-1))
  let p1 := prodP (pc (4)) p0
  let p2 := sqP px
  let p3 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)) p2
  let p4 := sqP py
  let p5 := prodP p3 p4
  let p6 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p7 := prodP p4 py
  let p8 := prodP p6 p7
  let p9 := plus p5 p8
  let p10 := sqP p2
  let p11 := prodP (pc (-4*(k:Int)^2)) p10
  let p12 := prodP p2 px
  let p13 := prodP (pc (8*(k:Int)^2)) p12
  let p14 := prodP p13 py
  let p15 := plus p11 p14
  let p16 := prodP (pc (-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) p2
  let p17 := prodP p16 p4
  let p18 := plus p15 p17
  let p19 := plus p9 p18
  let p20 := prodP p1 p19
  let p21 := prodP (pc (4*(k:Int))) px
  let p22 := prodP p21 py
  let p23 := prodP (pc (12*(w.center:Int))) p4
  let p24 := plus p22 p23
  let p25 := prodP (pc (-4*(k:Int))) p2
  let p26 := prodP (pc (8*(k:Int))) px
  let p27 := prodP p26 py
  let p28 := plus p25 p27
  let p29 := plus p24 p28
  let p30 := sqP p29
  let p31 := minus p20 p30
  let p32 := sqP p27
  let p33 := prodP p31 p32
  let p34 := plus p22 p25
  let p35 := prodP p34 p29
  let p36 := plus (pc (2)) (pc (0))
  let p37 := prodP (pc (2)) p36
  let p38 := prodP p37 p19
  let p39 := minus p35 p38
  let p40 := prodP (pc (2)) p39
  let p41 := prodP p40 p27
  let p42 := prodP p41 p23
  let p43 := plus p33 p42
  let p44 := plus (pc (0)) (pc (0))
  let p45 := prodP (pc (4)) p44
  let p46 := prodP p45 p19
  let p47 := sqP p34
  let p48 := minus p46 p47
  let p49 := sqP p23
  let p50 := prodP p48 p49
  let p51 := plus p43 p50
  let p52 := prodP p36 p29
  let p53 := prodP (pc (2)) p0
  let p54 := prodP p53 p34
  let p55 := minus p52 p54
  let p56 := prodP (pc (2)) p55
  let p57 := prodP p56 p27
  let p58 := prodP (pc (24*(w.center:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int) + 24*(k:Int)*(w.top:Int))) p2
  let p59 := prodP p58 p4
  let p60 := plus p59 p8
  let p61 := prodP p57 p60
  let p62 := plus p51 p61
  let p63 := prodP p36 p34
  let p64 := prodP (pc (2)) p44
  let p65 := prodP p64 p29
  let p66 := minus p63 p65
  let p67 := prodP (pc (2)) p66
  let p68 := prodP p67 p23
  let p69 := prodP p68 p60
  let p70 := plus p62 p69
  let p71 := prodP p45 p0
  let p72 := sqP p36
  let p73 := minus p71 p72
  let p74 := sqP p60
  let p75 := prodP p73 p74
  let p76 := plus p70 p75
  let p77 := prodP (pc (4)) (pc (0))
  let p78 := prodP p77 p9
  let p79 := sqP p24
  let p80 := minus p78 p79
  let p81 := prodP p80 p32
  let p82 := prodP p22 p24
  let p83 := prodP (pc (2)) (pc (2))
  let p84 := prodP p83 p9
  let p85 := minus p82 p84
  let p86 := prodP (pc (2)) p85
  let p87 := prodP p86 p27
  let p88 := prodP p87 p23
  let p89 := plus p81 p88
  let p90 := sqP p22
  let p91 := minus p78 p90
  let p92 := prodP p91 p49
  let p93 := plus p89 p92
  let p94 := prodP (pc (2)) p24
  let p95 := prodP (pc (2)) (pc (0))
  let p96 := prodP p95 p22
  let p97 := minus p94 p96
  let p98 := prodP (pc (2)) p97
  let p99 := prodP p98 p27
  let p100 := prodP p99 p60
  let p101 := plus p93 p100
  let p102 := prodP (pc (2)) p22
  let p103 := prodP p95 p24
  let p104 := minus p102 p103
  let p105 := prodP (pc (2)) p104
  let p106 := prodP p105 p23
  let p107 := prodP p106 p60
  let p108 := plus p101 p107
  let p109 := prodP p77 (pc (0))
  let p110 := sqP (pc (2))
  let p111 := minus p109 p110
  let p112 := prodP p111 p74
  let p113 := plus p108 p112
  let p114 := minus p76 p113
  let p115 := prodP (pc (4)) (pc (-1))
  let p116 := prodP p115 p18
  let p117 := sqP p28
  let p118 := minus p116 p117
  let p119 := prodP p118 p32
  let p120 := prodP p25 p28
  let p121 := prodP p95 p18
  let p122 := minus p120 p121
  let p123 := prodP (pc (2)) p122
  let p124 := prodP p123 p27
  let p125 := prodP p124 p23
  let p126 := plus p119 p125
  let p127 := prodP p77 p18
  let p128 := sqP p25
  let p129 := minus p127 p128
  let p130 := prodP p129 p49
  let p131 := plus p126 p130
  let p132 := prodP (pc (0)) p28
  let p133 := prodP (pc (2)) (pc (-1))
  let p134 := prodP p133 p25
  let p135 := minus p132 p134
  let p136 := prodP (pc (2)) p135
  let p137 := prodP p136 p27
  let p138 := prodP p137 p60
  let p139 := plus p131 p138
  let p140 := prodP (pc (0)) p25
  let p141 := prodP p95 p28
  let p142 := minus p140 p141
  let p143 := prodP (pc (2)) p142
  let p144 := prodP p143 p23
  let p145 := prodP p144 p60
  let p146 := plus p139 p145
  let p147 := prodP p77 (pc (-1))
  let p148 := sqP (pc (0))
  let p149 := minus p147 p148
  let p150 := prodP p149 p74
  let p151 := plus p146 p150
  let p152 := minus p114 p151
  let p153 := sqP p152
  let p154 := prodP (pc (4)) p113
  let p155 := prodP p154 p151
  let p156 := minus p153 p155
  p156

theorem projectP11000 (k : Nat) (w : Five) :
    Projected k w P1 ⟨true,false,false,false⟩ 16 (packetP11000 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP110000 k w x y).at3 X Y 1=0 := by
    simp [eP110000,Conic.at3] <;> grind
  have h1 : (eP110001 k w x y).at3 X Y 1=0 := by
    simp [eP110001,Conic.at3] <;> grind
  have h2 : (eP110002 k w x y).at3 X Y 1=0 := by
    simp [eP110002,Line.at3] <;> grind
  have root := pencil (by decide : (1:Int)≠0) h2 h0 h1
  have b0 := ta (tc x y (0)) (tc x y (-1))
  have b1 := tm (tc x y (4)) b0
  have b2 := tq (tx x y)
  have b3 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)) b2
  have b4 := tq (ty x y)
  have b5 := tm b3 b4
  have b6 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b7 := tm b4 (ty x y)
  have b8 := tm b6 b7
  have b9 := ta b5 b8
  have b10 := tq b2
  have b11 := tm (tc x y (-4*(k:Int)^2)) b10
  have b12 := tm b2 (tx x y)
  have b13 := tm (tc x y (8*(k:Int)^2)) b12
  have b14 := tm b13 (ty x y)
  have b15 := ta b11 b14
  have b16 := tm (tc x y (-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) b2
  have b17 := tm b16 b4
  have b18 := ta b15 b17
  have b19 := ta b9 b18
  have b20 := tm b1 b19
  have b21 := tm (tc x y (4*(k:Int))) (tx x y)
  have b22 := tm b21 (ty x y)
  have b23 := tm (tc x y (12*(w.center:Int))) b4
  have b24 := ta b22 b23
  have b25 := tm (tc x y (-4*(k:Int))) b2
  have b26 := tm (tc x y (8*(k:Int))) (tx x y)
  have b27 := tm b26 (ty x y)
  have b28 := ta b25 b27
  have b29 := ta b24 b28
  have b30 := tq b29
  have b31 := ts b20 b30
  have b32 := tq b27
  have b33 := tm b31 b32
  have b34 := ta b22 b25
  have b35 := tm b34 b29
  have b36 := ta (tc x y (2)) (tc x y (0))
  have b37 := tm (tc x y (2)) b36
  have b38 := tm b37 b19
  have b39 := ts b35 b38
  have b40 := tm (tc x y (2)) b39
  have b41 := tm b40 b27
  have b42 := tm b41 b23
  have b43 := ta b33 b42
  have b44 := ta (tc x y (0)) (tc x y (0))
  have b45 := tm (tc x y (4)) b44
  have b46 := tm b45 b19
  have b47 := tq b34
  have b48 := ts b46 b47
  have b49 := tq b23
  have b50 := tm b48 b49
  have b51 := ta b43 b50
  have b52 := tm b36 b29
  have b53 := tm (tc x y (2)) b0
  have b54 := tm b53 b34
  have b55 := ts b52 b54
  have b56 := tm (tc x y (2)) b55
  have b57 := tm b56 b27
  have b58 := tm (tc x y (24*(w.center:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int) + 24*(k:Int)*(w.top:Int))) b2
  have b59 := tm b58 b4
  have b60 := ta b59 b8
  have b61 := tm b57 b60
  have b62 := ta b51 b61
  have b63 := tm b36 b34
  have b64 := tm (tc x y (2)) b44
  have b65 := tm b64 b29
  have b66 := ts b63 b65
  have b67 := tm (tc x y (2)) b66
  have b68 := tm b67 b23
  have b69 := tm b68 b60
  have b70 := ta b62 b69
  have b71 := tm b45 b0
  have b72 := tq b36
  have b73 := ts b71 b72
  have b74 := tq b60
  have b75 := tm b73 b74
  have b76 := ta b70 b75
  have b77 := tm (tc x y (4)) (tc x y (0))
  have b78 := tm b77 b9
  have b79 := tq b24
  have b80 := ts b78 b79
  have b81 := tm b80 b32
  have b82 := tm b22 b24
  have b83 := tm (tc x y (2)) (tc x y (2))
  have b84 := tm b83 b9
  have b85 := ts b82 b84
  have b86 := tm (tc x y (2)) b85
  have b87 := tm b86 b27
  have b88 := tm b87 b23
  have b89 := ta b81 b88
  have b90 := tq b22
  have b91 := ts b78 b90
  have b92 := tm b91 b49
  have b93 := ta b89 b92
  have b94 := tm (tc x y (2)) b24
  have b95 := tm (tc x y (2)) (tc x y (0))
  have b96 := tm b95 b22
  have b97 := ts b94 b96
  have b98 := tm (tc x y (2)) b97
  have b99 := tm b98 b27
  have b100 := tm b99 b60
  have b101 := ta b93 b100
  have b102 := tm (tc x y (2)) b22
  have b103 := tm b95 b24
  have b104 := ts b102 b103
  have b105 := tm (tc x y (2)) b104
  have b106 := tm b105 b23
  have b107 := tm b106 b60
  have b108 := ta b101 b107
  have b109 := tm b77 (tc x y (0))
  have b110 := tq (tc x y (2))
  have b111 := ts b109 b110
  have b112 := tm b111 b74
  have b113 := ta b108 b112
  have b114 := ts b76 b113
  have b115 := tm (tc x y (4)) (tc x y (-1))
  have b116 := tm b115 b18
  have b117 := tq b28
  have b118 := ts b116 b117
  have b119 := tm b118 b32
  have b120 := tm b25 b28
  have b121 := tm b95 b18
  have b122 := ts b120 b121
  have b123 := tm (tc x y (2)) b122
  have b124 := tm b123 b27
  have b125 := tm b124 b23
  have b126 := ta b119 b125
  have b127 := tm b77 b18
  have b128 := tq b25
  have b129 := ts b127 b128
  have b130 := tm b129 b49
  have b131 := ta b126 b130
  have b132 := tm (tc x y (0)) b28
  have b133 := tm (tc x y (2)) (tc x y (-1))
  have b134 := tm b133 b25
  have b135 := ts b132 b134
  have b136 := tm (tc x y (2)) b135
  have b137 := tm b136 b27
  have b138 := tm b137 b60
  have b139 := ta b131 b138
  have b140 := tm (tc x y (0)) b25
  have b141 := tm b95 b28
  have b142 := ts b140 b141
  have b143 := tm (tc x y (2)) b142
  have b144 := tm b143 b23
  have b145 := tm b144 b60
  have b146 := ta b139 b145
  have b147 := tm b77 (tc x y (-1))
  have b148 := tq (tc x y (0))
  have b149 := ts b147 b148
  have b150 := tm b149 b74
  have b151 := ta b146 b150
  have b152 := ts b114 b151
  have b153 := tq b152
  have b154 := tm (tc x y (4)) b113
  have b155 := tm b154 b151
  have b156 := ts b153 b155
  rw [← root]
  exact b156
#print axioms projectP11000

end Gate66
