import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP310000 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (1),
    ((((4*(k:Int))*x)*y)+((-12*(w.center:Int))*(y^2))),
    (((8*(k:Int))*x)*y),
    (((((-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩
private def eP310001 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (2),
    (2),
    (((4*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y)),
    (((8*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((((8*(k:Int)^2)*((x^2)^2))+(((-16*(k:Int)^2)*((x^2)*x))*y))+(((8*(k:Int)^2 - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))⟩
private def eP310002 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((4*(k:Int))*(x^2)),
    (((4*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((((4*(k:Int)^2)*((x^2)^2))+(((-8*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩

def packetP31000 (k : Nat) (w : Five) : Packet :=
  let p0 := plus (pc (1)) (pc (2))
  let p1 := prodP (pc (4)) p0
  let p2 := sqP px
  let p3 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p2
  let p4 := sqP py
  let p5 := prodP p3 p4
  let p6 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p7 := prodP p4 py
  let p8 := prodP p6 p7
  let p9 := plus p5 p8
  let p10 := sqP p4
  let p11 := prodP (pc (-36*(w.center:Int)^2)) p10
  let p12 := plus p9 p11
  let p13 := sqP p2
  let p14 := prodP (pc (8*(k:Int)^2)) p13
  let p15 := prodP p2 px
  let p16 := prodP (pc (-16*(k:Int)^2)) p15
  let p17 := prodP p16 py
  let p18 := plus p14 p17
  let p19 := prodP (pc (8*(k:Int)^2 - 24*(k:Int)*(w.top:Int))) p2
  let p20 := prodP p19 p4
  let p21 := plus p18 p20
  let p22 := plus p12 p21
  let p23 := prodP p1 p22
  let p24 := prodP (pc (8*(k:Int))) px
  let p25 := prodP p24 py
  let p26 := prodP (pc (8*(k:Int))) p2
  let p27 := prodP (pc (-8*(k:Int))) px
  let p28 := prodP p27 py
  let p29 := plus p26 p28
  let p30 := plus p25 p29
  let p31 := sqP p30
  let p32 := minus p23 p31
  let p33 := prodP (pc (4*(k:Int))) p2
  let p34 := sqP p33
  let p35 := prodP p32 p34
  let p36 := prodP (pc (4*(k:Int))) px
  let p37 := prodP p36 py
  let p38 := prodP (pc (-12*(w.center:Int))) p4
  let p39 := plus p37 p38
  let p40 := prodP (pc (-4*(k:Int))) px
  let p41 := prodP p40 py
  let p42 := plus p33 p41
  let p43 := plus p39 p42
  let p44 := prodP p43 p30
  let p45 := plus (pc (0)) (pc (2))
  let p46 := prodP (pc (2)) p45
  let p47 := prodP p46 p22
  let p48 := minus p44 p47
  let p49 := prodP (pc (2)) p48
  let p50 := prodP p49 p33
  let p51 := plus p33 p28
  let p52 := prodP p50 p51
  let p53 := plus p35 p52
  let p54 := plus (pc (-1)) (pc (0))
  let p55 := prodP (pc (4)) p54
  let p56 := prodP p55 p22
  let p57 := sqP p43
  let p58 := minus p56 p57
  let p59 := sqP p51
  let p60 := prodP p58 p59
  let p61 := plus p53 p60
  let p62 := prodP p45 p30
  let p63 := prodP (pc (2)) p0
  let p64 := prodP p63 p43
  let p65 := minus p62 p64
  let p66 := prodP (pc (2)) p65
  let p67 := prodP p66 p33
  let p68 := prodP (pc (4*(k:Int)^2)) p13
  let p69 := prodP (pc (-8*(k:Int)^2)) p15
  let p70 := prodP p69 py
  let p71 := plus p68 p70
  let p72 := prodP (pc (24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p2
  let p73 := prodP p72 p4
  let p74 := plus p71 p73
  let p75 := prodP p67 p74
  let p76 := plus p61 p75
  let p77 := prodP p45 p43
  let p78 := prodP (pc (2)) p54
  let p79 := prodP p78 p30
  let p80 := minus p77 p79
  let p81 := prodP (pc (2)) p80
  let p82 := prodP p81 p51
  let p83 := prodP p82 p74
  let p84 := plus p76 p83
  let p85 := prodP p55 p0
  let p86 := sqP p45
  let p87 := minus p85 p86
  let p88 := sqP p74
  let p89 := prodP p87 p88
  let p90 := plus p84 p89
  let p91 := prodP (pc (4)) (pc (1))
  let p92 := prodP p91 p12
  let p93 := sqP p25
  let p94 := minus p92 p93
  let p95 := prodP p94 p34
  let p96 := prodP p39 p25
  let p97 := prodP (pc (2)) (pc (0))
  let p98 := prodP p97 p12
  let p99 := minus p96 p98
  let p100 := prodP (pc (2)) p99
  let p101 := prodP p100 p33
  let p102 := prodP p101 p51
  let p103 := plus p95 p102
  let p104 := prodP (pc (4)) (pc (-1))
  let p105 := prodP p104 p12
  let p106 := sqP p39
  let p107 := minus p105 p106
  let p108 := prodP p107 p59
  let p109 := plus p103 p108
  let p110 := prodP (pc (0)) p25
  let p111 := prodP (pc (2)) (pc (1))
  let p112 := prodP p111 p39
  let p113 := minus p110 p112
  let p114 := prodP (pc (2)) p113
  let p115 := prodP p114 p33
  let p116 := prodP p115 p74
  let p117 := plus p109 p116
  let p118 := prodP (pc (0)) p39
  let p119 := prodP (pc (2)) (pc (-1))
  let p120 := prodP p119 p25
  let p121 := minus p118 p120
  let p122 := prodP (pc (2)) p121
  let p123 := prodP p122 p51
  let p124 := prodP p123 p74
  let p125 := plus p117 p124
  let p126 := prodP p104 (pc (1))
  let p127 := sqP (pc (0))
  let p128 := minus p126 p127
  let p129 := prodP p128 p88
  let p130 := plus p125 p129
  let p131 := minus p90 p130
  let p132 := prodP (pc (4)) (pc (2))
  let p133 := prodP p132 p21
  let p134 := sqP p29
  let p135 := minus p133 p134
  let p136 := prodP p135 p34
  let p137 := prodP p42 p29
  let p138 := prodP (pc (2)) (pc (2))
  let p139 := prodP p138 p21
  let p140 := minus p137 p139
  let p141 := prodP (pc (2)) p140
  let p142 := prodP p141 p33
  let p143 := prodP p142 p51
  let p144 := plus p136 p143
  let p145 := prodP (pc (4)) (pc (0))
  let p146 := prodP p145 p21
  let p147 := sqP p42
  let p148 := minus p146 p147
  let p149 := prodP p148 p59
  let p150 := plus p144 p149
  let p151 := prodP (pc (2)) p29
  let p152 := prodP p138 p42
  let p153 := minus p151 p152
  let p154 := prodP (pc (2)) p153
  let p155 := prodP p154 p33
  let p156 := prodP p155 p74
  let p157 := plus p150 p156
  let p158 := prodP (pc (2)) p42
  let p159 := prodP p97 p29
  let p160 := minus p158 p159
  let p161 := prodP (pc (2)) p160
  let p162 := prodP p161 p51
  let p163 := prodP p162 p74
  let p164 := plus p157 p163
  let p165 := prodP p145 (pc (2))
  let p166 := sqP (pc (2))
  let p167 := minus p165 p166
  let p168 := prodP p167 p88
  let p169 := plus p164 p168
  let p170 := minus p131 p169
  let p171 := sqP p170
  let p172 := prodP (pc (4)) p130
  let p173 := prodP p172 p169
  let p174 := minus p171 p173
  p174

theorem projectP31000 (k : Nat) (w : Five) :
    Projected k w P3 ⟨true,false,false,false⟩ 16 (packetP31000 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP310000 k w x y).at3 X Y 1=0 := by
    simp [eP310000,Conic.at3] <;> grind
  have h1 : (eP310001 k w x y).at3 X Y 1=0 := by
    simp [eP310001,Conic.at3] <;> grind
  have h2 : (eP310002 k w x y).at3 X Y 1=0 := by
    simp [eP310002,Line.at3] <;> grind
  have root := pencil (by decide : (1:Int)≠0) h2 h0 h1
  have b0 := ta (tc x y (1)) (tc x y (2))
  have b1 := tm (tc x y (4)) b0
  have b2 := tq (tx x y)
  have b3 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b2
  have b4 := tq (ty x y)
  have b5 := tm b3 b4
  have b6 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b7 := tm b4 (ty x y)
  have b8 := tm b6 b7
  have b9 := ta b5 b8
  have b10 := tq b4
  have b11 := tm (tc x y (-36*(w.center:Int)^2)) b10
  have b12 := ta b9 b11
  have b13 := tq b2
  have b14 := tm (tc x y (8*(k:Int)^2)) b13
  have b15 := tm b2 (tx x y)
  have b16 := tm (tc x y (-16*(k:Int)^2)) b15
  have b17 := tm b16 (ty x y)
  have b18 := ta b14 b17
  have b19 := tm (tc x y (8*(k:Int)^2 - 24*(k:Int)*(w.top:Int))) b2
  have b20 := tm b19 b4
  have b21 := ta b18 b20
  have b22 := ta b12 b21
  have b23 := tm b1 b22
  have b24 := tm (tc x y (8*(k:Int))) (tx x y)
  have b25 := tm b24 (ty x y)
  have b26 := tm (tc x y (8*(k:Int))) b2
  have b27 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b28 := tm b27 (ty x y)
  have b29 := ta b26 b28
  have b30 := ta b25 b29
  have b31 := tq b30
  have b32 := ts b23 b31
  have b33 := tm (tc x y (4*(k:Int))) b2
  have b34 := tq b33
  have b35 := tm b32 b34
  have b36 := tm (tc x y (4*(k:Int))) (tx x y)
  have b37 := tm b36 (ty x y)
  have b38 := tm (tc x y (-12*(w.center:Int))) b4
  have b39 := ta b37 b38
  have b40 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b41 := tm b40 (ty x y)
  have b42 := ta b33 b41
  have b43 := ta b39 b42
  have b44 := tm b43 b30
  have b45 := ta (tc x y (0)) (tc x y (2))
  have b46 := tm (tc x y (2)) b45
  have b47 := tm b46 b22
  have b48 := ts b44 b47
  have b49 := tm (tc x y (2)) b48
  have b50 := tm b49 b33
  have b51 := ta b33 b28
  have b52 := tm b50 b51
  have b53 := ta b35 b52
  have b54 := ta (tc x y (-1)) (tc x y (0))
  have b55 := tm (tc x y (4)) b54
  have b56 := tm b55 b22
  have b57 := tq b43
  have b58 := ts b56 b57
  have b59 := tq b51
  have b60 := tm b58 b59
  have b61 := ta b53 b60
  have b62 := tm b45 b30
  have b63 := tm (tc x y (2)) b0
  have b64 := tm b63 b43
  have b65 := ts b62 b64
  have b66 := tm (tc x y (2)) b65
  have b67 := tm b66 b33
  have b68 := tm (tc x y (4*(k:Int)^2)) b13
  have b69 := tm (tc x y (-8*(k:Int)^2)) b15
  have b70 := tm b69 (ty x y)
  have b71 := ta b68 b70
  have b72 := tm (tc x y (24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b2
  have b73 := tm b72 b4
  have b74 := ta b71 b73
  have b75 := tm b67 b74
  have b76 := ta b61 b75
  have b77 := tm b45 b43
  have b78 := tm (tc x y (2)) b54
  have b79 := tm b78 b30
  have b80 := ts b77 b79
  have b81 := tm (tc x y (2)) b80
  have b82 := tm b81 b51
  have b83 := tm b82 b74
  have b84 := ta b76 b83
  have b85 := tm b55 b0
  have b86 := tq b45
  have b87 := ts b85 b86
  have b88 := tq b74
  have b89 := tm b87 b88
  have b90 := ta b84 b89
  have b91 := tm (tc x y (4)) (tc x y (1))
  have b92 := tm b91 b12
  have b93 := tq b25
  have b94 := ts b92 b93
  have b95 := tm b94 b34
  have b96 := tm b39 b25
  have b97 := tm (tc x y (2)) (tc x y (0))
  have b98 := tm b97 b12
  have b99 := ts b96 b98
  have b100 := tm (tc x y (2)) b99
  have b101 := tm b100 b33
  have b102 := tm b101 b51
  have b103 := ta b95 b102
  have b104 := tm (tc x y (4)) (tc x y (-1))
  have b105 := tm b104 b12
  have b106 := tq b39
  have b107 := ts b105 b106
  have b108 := tm b107 b59
  have b109 := ta b103 b108
  have b110 := tm (tc x y (0)) b25
  have b111 := tm (tc x y (2)) (tc x y (1))
  have b112 := tm b111 b39
  have b113 := ts b110 b112
  have b114 := tm (tc x y (2)) b113
  have b115 := tm b114 b33
  have b116 := tm b115 b74
  have b117 := ta b109 b116
  have b118 := tm (tc x y (0)) b39
  have b119 := tm (tc x y (2)) (tc x y (-1))
  have b120 := tm b119 b25
  have b121 := ts b118 b120
  have b122 := tm (tc x y (2)) b121
  have b123 := tm b122 b51
  have b124 := tm b123 b74
  have b125 := ta b117 b124
  have b126 := tm b104 (tc x y (1))
  have b127 := tq (tc x y (0))
  have b128 := ts b126 b127
  have b129 := tm b128 b88
  have b130 := ta b125 b129
  have b131 := ts b90 b130
  have b132 := tm (tc x y (4)) (tc x y (2))
  have b133 := tm b132 b21
  have b134 := tq b29
  have b135 := ts b133 b134
  have b136 := tm b135 b34
  have b137 := tm b42 b29
  have b138 := tm (tc x y (2)) (tc x y (2))
  have b139 := tm b138 b21
  have b140 := ts b137 b139
  have b141 := tm (tc x y (2)) b140
  have b142 := tm b141 b33
  have b143 := tm b142 b51
  have b144 := ta b136 b143
  have b145 := tm (tc x y (4)) (tc x y (0))
  have b146 := tm b145 b21
  have b147 := tq b42
  have b148 := ts b146 b147
  have b149 := tm b148 b59
  have b150 := ta b144 b149
  have b151 := tm (tc x y (2)) b29
  have b152 := tm b138 b42
  have b153 := ts b151 b152
  have b154 := tm (tc x y (2)) b153
  have b155 := tm b154 b33
  have b156 := tm b155 b74
  have b157 := ta b150 b156
  have b158 := tm (tc x y (2)) b42
  have b159 := tm b97 b29
  have b160 := ts b158 b159
  have b161 := tm (tc x y (2)) b160
  have b162 := tm b161 b51
  have b163 := tm b162 b74
  have b164 := ta b157 b163
  have b165 := tm b145 (tc x y (2))
  have b166 := tq (tc x y (2))
  have b167 := ts b165 b166
  have b168 := tm b167 b88
  have b169 := ta b164 b168
  have b170 := ts b131 b169
  have b171 := tq b170
  have b172 := tm (tc x y (4)) b130
  have b173 := tm b172 b169
  have b174 := ts b171 b173
  rw [← root]
  exact b174
#print axioms projectP31000

end Gate66
