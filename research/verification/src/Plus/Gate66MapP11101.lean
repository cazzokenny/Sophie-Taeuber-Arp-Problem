import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP111010 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (2),
    (0),
    (((4*(k:Int))*(x^2))+(((4*(k:Int))*x)*y)),
    ((((-4*(k:Int))*x)*y)+((12*(w.center:Int))*(y^2))),
    (((((-8*(k:Int)^2)*((x^2)*x))*y)+(((24*(w.center:Int)*(k:Int) - 8*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eP111011 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (0),
    (1),
    ((-4*(k:Int))*(x^2)),
    (((8*(k:Int))*x)*y),
    ((((8*(k:Int)^2)*((x^2)*x))*y)+(((-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eP111012 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-8*(k:Int))*x)*y),
    ((-12*(w.center:Int))*(y^2)),
    ((((-24*(w.center:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2))+(((-24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetP11101 (k : Nat) (w : Five) : Packet :=
  let p0 := plus (pc (0)) (pc (1))
  let p1 := prodP (pc (4)) p0
  let p2 := sqP px
  let p3 := prodP p2 px
  let p4 := prodP (pc (-8*(k:Int)^2)) p3
  let p5 := prodP p4 py
  let p6 := prodP (pc (24*(w.center:Int)*(k:Int) - 8*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p2
  let p7 := sqP py
  let p8 := prodP p6 p7
  let p9 := plus p5 p8
  let p10 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p11 := prodP p7 py
  let p12 := prodP p10 p11
  let p13 := plus p9 p12
  let p14 := prodP (pc (8*(k:Int)^2)) p3
  let p15 := prodP p14 py
  let p16 := prodP (pc (-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) p2
  let p17 := prodP p16 p7
  let p18 := plus p15 p17
  let p19 := plus p13 p18
  let p20 := prodP p1 p19
  let p21 := prodP (pc (-4*(k:Int))) px
  let p22 := prodP p21 py
  let p23 := prodP (pc (12*(w.center:Int))) p7
  let p24 := plus p22 p23
  let p25 := prodP (pc (8*(k:Int))) px
  let p26 := prodP p25 py
  let p27 := plus p24 p26
  let p28 := sqP p27
  let p29 := minus p20 p28
  let p30 := prodP (pc (-8*(k:Int))) px
  let p31 := prodP p30 py
  let p32 := sqP p31
  let p33 := prodP p29 p32
  let p34 := prodP (pc (4*(k:Int))) p2
  let p35 := prodP (pc (4*(k:Int))) px
  let p36 := prodP p35 py
  let p37 := plus p34 p36
  let p38 := prodP (pc (-4*(k:Int))) p2
  let p39 := plus p37 p38
  let p40 := prodP p39 p27
  let p41 := plus (pc (2)) (pc (0))
  let p42 := prodP (pc (2)) p41
  let p43 := prodP p42 p19
  let p44 := minus p40 p43
  let p45 := prodP (pc (2)) p44
  let p46 := prodP p45 p31
  let p47 := prodP (pc (-12*(w.center:Int))) p7
  let p48 := prodP p46 p47
  let p49 := plus p33 p48
  let p50 := plus (pc (0)) (pc (0))
  let p51 := prodP (pc (4)) p50
  let p52 := prodP p51 p19
  let p53 := sqP p39
  let p54 := minus p52 p53
  let p55 := sqP p47
  let p56 := prodP p54 p55
  let p57 := plus p49 p56
  let p58 := prodP p41 p27
  let p59 := prodP (pc (2)) p0
  let p60 := prodP p59 p39
  let p61 := minus p58 p60
  let p62 := prodP (pc (2)) p61
  let p63 := prodP p62 p31
  let p64 := prodP (pc (-24*(w.center:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) p2
  let p65 := prodP p64 p7
  let p66 := prodP (pc (-24*(w.center:Int)*(k:Int))) px
  let p67 := prodP p66 p11
  let p68 := plus p65 p67
  let p69 := prodP p63 p68
  let p70 := plus p57 p69
  let p71 := prodP p41 p39
  let p72 := prodP (pc (2)) p50
  let p73 := prodP p72 p27
  let p74 := minus p71 p73
  let p75 := prodP (pc (2)) p74
  let p76 := prodP p75 p47
  let p77 := prodP p76 p68
  let p78 := plus p70 p77
  let p79 := prodP p51 p0
  let p80 := sqP p41
  let p81 := minus p79 p80
  let p82 := sqP p68
  let p83 := prodP p81 p82
  let p84 := plus p78 p83
  let p85 := prodP (pc (4)) (pc (0))
  let p86 := prodP p85 p13
  let p87 := sqP p24
  let p88 := minus p86 p87
  let p89 := prodP p88 p32
  let p90 := prodP p37 p24
  let p91 := prodP (pc (2)) (pc (2))
  let p92 := prodP p91 p13
  let p93 := minus p90 p92
  let p94 := prodP (pc (2)) p93
  let p95 := prodP p94 p31
  let p96 := prodP p95 p47
  let p97 := plus p89 p96
  let p98 := sqP p37
  let p99 := minus p86 p98
  let p100 := prodP p99 p55
  let p101 := plus p97 p100
  let p102 := prodP (pc (2)) p24
  let p103 := prodP (pc (2)) (pc (0))
  let p104 := prodP p103 p37
  let p105 := minus p102 p104
  let p106 := prodP (pc (2)) p105
  let p107 := prodP p106 p31
  let p108 := prodP p107 p68
  let p109 := plus p101 p108
  let p110 := prodP (pc (2)) p37
  let p111 := prodP p103 p24
  let p112 := minus p110 p111
  let p113 := prodP (pc (2)) p112
  let p114 := prodP p113 p47
  let p115 := prodP p114 p68
  let p116 := plus p109 p115
  let p117 := prodP p85 (pc (0))
  let p118 := sqP (pc (2))
  let p119 := minus p117 p118
  let p120 := prodP p119 p82
  let p121 := plus p116 p120
  let p122 := minus p84 p121
  let p123 := prodP (pc (4)) (pc (1))
  let p124 := prodP p123 p18
  let p125 := sqP p26
  let p126 := minus p124 p125
  let p127 := prodP p126 p32
  let p128 := prodP p38 p26
  let p129 := prodP p103 p18
  let p130 := minus p128 p129
  let p131 := prodP (pc (2)) p130
  let p132 := prodP p131 p31
  let p133 := prodP p132 p47
  let p134 := plus p127 p133
  let p135 := prodP p85 p18
  let p136 := sqP p38
  let p137 := minus p135 p136
  let p138 := prodP p137 p55
  let p139 := plus p134 p138
  let p140 := prodP (pc (0)) p26
  let p141 := prodP (pc (2)) (pc (1))
  let p142 := prodP p141 p38
  let p143 := minus p140 p142
  let p144 := prodP (pc (2)) p143
  let p145 := prodP p144 p31
  let p146 := prodP p145 p68
  let p147 := plus p139 p146
  let p148 := prodP (pc (0)) p38
  let p149 := prodP p103 p26
  let p150 := minus p148 p149
  let p151 := prodP (pc (2)) p150
  let p152 := prodP p151 p47
  let p153 := prodP p152 p68
  let p154 := plus p147 p153
  let p155 := prodP p85 (pc (1))
  let p156 := sqP (pc (0))
  let p157 := minus p155 p156
  let p158 := prodP p157 p82
  let p159 := plus p154 p158
  let p160 := minus p122 p159
  let p161 := sqP p160
  let p162 := prodP (pc (4)) p121
  let p163 := prodP p162 p159
  let p164 := minus p161 p163
  p164

theorem projectP11101 (k : Nat) (w : Five) :
    Projected k w P1 ⟨true,true,false,true⟩ 16 (packetP11101 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP111010 k w x y).at3 X Y 1=0 := by
    simp [eP111010,Conic.at3] <;> grind
  have h1 : (eP111011 k w x y).at3 X Y 1=0 := by
    simp [eP111011,Conic.at3] <;> grind
  have h2 : (eP111012 k w x y).at3 X Y 1=0 := by
    simp [eP111012,Line.at3] <;> grind
  have root := pencil (by decide : (1:Int)≠0) h2 h0 h1
  have b0 := ta (tc x y (0)) (tc x y (1))
  have b1 := tm (tc x y (4)) b0
  have b2 := tq (tx x y)
  have b3 := tm b2 (tx x y)
  have b4 := tm (tc x y (-8*(k:Int)^2)) b3
  have b5 := tm b4 (ty x y)
  have b6 := tm (tc x y (24*(w.center:Int)*(k:Int) - 8*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b2
  have b7 := tq (ty x y)
  have b8 := tm b6 b7
  have b9 := ta b5 b8
  have b10 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b11 := tm b7 (ty x y)
  have b12 := tm b10 b11
  have b13 := ta b9 b12
  have b14 := tm (tc x y (8*(k:Int)^2)) b3
  have b15 := tm b14 (ty x y)
  have b16 := tm (tc x y (-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) b2
  have b17 := tm b16 b7
  have b18 := ta b15 b17
  have b19 := ta b13 b18
  have b20 := tm b1 b19
  have b21 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b22 := tm b21 (ty x y)
  have b23 := tm (tc x y (12*(w.center:Int))) b7
  have b24 := ta b22 b23
  have b25 := tm (tc x y (8*(k:Int))) (tx x y)
  have b26 := tm b25 (ty x y)
  have b27 := ta b24 b26
  have b28 := tq b27
  have b29 := ts b20 b28
  have b30 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b31 := tm b30 (ty x y)
  have b32 := tq b31
  have b33 := tm b29 b32
  have b34 := tm (tc x y (4*(k:Int))) b2
  have b35 := tm (tc x y (4*(k:Int))) (tx x y)
  have b36 := tm b35 (ty x y)
  have b37 := ta b34 b36
  have b38 := tm (tc x y (-4*(k:Int))) b2
  have b39 := ta b37 b38
  have b40 := tm b39 b27
  have b41 := ta (tc x y (2)) (tc x y (0))
  have b42 := tm (tc x y (2)) b41
  have b43 := tm b42 b19
  have b44 := ts b40 b43
  have b45 := tm (tc x y (2)) b44
  have b46 := tm b45 b31
  have b47 := tm (tc x y (-12*(w.center:Int))) b7
  have b48 := tm b46 b47
  have b49 := ta b33 b48
  have b50 := ta (tc x y (0)) (tc x y (0))
  have b51 := tm (tc x y (4)) b50
  have b52 := tm b51 b19
  have b53 := tq b39
  have b54 := ts b52 b53
  have b55 := tq b47
  have b56 := tm b54 b55
  have b57 := ta b49 b56
  have b58 := tm b41 b27
  have b59 := tm (tc x y (2)) b0
  have b60 := tm b59 b39
  have b61 := ts b58 b60
  have b62 := tm (tc x y (2)) b61
  have b63 := tm b62 b31
  have b64 := tm (tc x y (-24*(w.center:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) b2
  have b65 := tm b64 b7
  have b66 := tm (tc x y (-24*(w.center:Int)*(k:Int))) (tx x y)
  have b67 := tm b66 b11
  have b68 := ta b65 b67
  have b69 := tm b63 b68
  have b70 := ta b57 b69
  have b71 := tm b41 b39
  have b72 := tm (tc x y (2)) b50
  have b73 := tm b72 b27
  have b74 := ts b71 b73
  have b75 := tm (tc x y (2)) b74
  have b76 := tm b75 b47
  have b77 := tm b76 b68
  have b78 := ta b70 b77
  have b79 := tm b51 b0
  have b80 := tq b41
  have b81 := ts b79 b80
  have b82 := tq b68
  have b83 := tm b81 b82
  have b84 := ta b78 b83
  have b85 := tm (tc x y (4)) (tc x y (0))
  have b86 := tm b85 b13
  have b87 := tq b24
  have b88 := ts b86 b87
  have b89 := tm b88 b32
  have b90 := tm b37 b24
  have b91 := tm (tc x y (2)) (tc x y (2))
  have b92 := tm b91 b13
  have b93 := ts b90 b92
  have b94 := tm (tc x y (2)) b93
  have b95 := tm b94 b31
  have b96 := tm b95 b47
  have b97 := ta b89 b96
  have b98 := tq b37
  have b99 := ts b86 b98
  have b100 := tm b99 b55
  have b101 := ta b97 b100
  have b102 := tm (tc x y (2)) b24
  have b103 := tm (tc x y (2)) (tc x y (0))
  have b104 := tm b103 b37
  have b105 := ts b102 b104
  have b106 := tm (tc x y (2)) b105
  have b107 := tm b106 b31
  have b108 := tm b107 b68
  have b109 := ta b101 b108
  have b110 := tm (tc x y (2)) b37
  have b111 := tm b103 b24
  have b112 := ts b110 b111
  have b113 := tm (tc x y (2)) b112
  have b114 := tm b113 b47
  have b115 := tm b114 b68
  have b116 := ta b109 b115
  have b117 := tm b85 (tc x y (0))
  have b118 := tq (tc x y (2))
  have b119 := ts b117 b118
  have b120 := tm b119 b82
  have b121 := ta b116 b120
  have b122 := ts b84 b121
  have b123 := tm (tc x y (4)) (tc x y (1))
  have b124 := tm b123 b18
  have b125 := tq b26
  have b126 := ts b124 b125
  have b127 := tm b126 b32
  have b128 := tm b38 b26
  have b129 := tm b103 b18
  have b130 := ts b128 b129
  have b131 := tm (tc x y (2)) b130
  have b132 := tm b131 b31
  have b133 := tm b132 b47
  have b134 := ta b127 b133
  have b135 := tm b85 b18
  have b136 := tq b38
  have b137 := ts b135 b136
  have b138 := tm b137 b55
  have b139 := ta b134 b138
  have b140 := tm (tc x y (0)) b26
  have b141 := tm (tc x y (2)) (tc x y (1))
  have b142 := tm b141 b38
  have b143 := ts b140 b142
  have b144 := tm (tc x y (2)) b143
  have b145 := tm b144 b31
  have b146 := tm b145 b68
  have b147 := ta b139 b146
  have b148 := tm (tc x y (0)) b38
  have b149 := tm b103 b26
  have b150 := ts b148 b149
  have b151 := tm (tc x y (2)) b150
  have b152 := tm b151 b47
  have b153 := tm b152 b68
  have b154 := ta b147 b153
  have b155 := tm b85 (tc x y (1))
  have b156 := tq (tc x y (0))
  have b157 := ts b155 b156
  have b158 := tm b157 b82
  have b159 := ta b154 b158
  have b160 := ts b122 b159
  have b161 := tq b160
  have b162 := tm (tc x y (4)) b121
  have b163 := tm b162 b159
  have b164 := ts b161 b163
  rw [← root]
  exact b164
#print axioms projectP11101

end Gate66
