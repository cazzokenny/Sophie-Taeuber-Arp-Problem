import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP311010 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (2),
    (0),
    (((8*(k:Int))*(x^2))+(((4*(k:Int))*x)*y)),
    ((((-8*(k:Int))*x)*y)+((12*(w.center:Int))*(y^2))),
    (((((-16*(k:Int)^2)*((x^2)*x))*y)+(((48*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 + 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eP311011 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (0),
    (1),
    ((-4*(k:Int))*(x^2)),
    (((8*(k:Int))*x)*y),
    ((((8*(k:Int)^2)*((x^2)*x))*y)+(((-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eP311012 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-8*(k:Int))*x)*y),
    ((((4*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)^2))+(((-8*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.center:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((-24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetP31101 (k : Nat) (w : Five) : Packet :=
  let p0 := plus (pc (0)) (pc (1))
  let p1 := prodP (pc (4)) p0
  let p2 := sqP px
  let p3 := prodP p2 px
  let p4 := prodP (pc (-16*(k:Int)^2)) p3
  let p5 := prodP p4 py
  let p6 := prodP (pc (48*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) p2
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
  let p21 := prodP (pc (-8*(k:Int))) px
  let p22 := prodP p21 py
  let p23 := prodP (pc (12*(w.center:Int))) p7
  let p24 := plus p22 p23
  let p25 := prodP (pc (8*(k:Int))) px
  let p26 := prodP p25 py
  let p27 := plus p24 p26
  let p28 := sqP p27
  let p29 := minus p20 p28
  let p30 := sqP p22
  let p31 := prodP p29 p30
  let p32 := prodP (pc (8*(k:Int))) p2
  let p33 := prodP (pc (4*(k:Int))) px
  let p34 := prodP p33 py
  let p35 := plus p32 p34
  let p36 := prodP (pc (-4*(k:Int))) p2
  let p37 := plus p35 p36
  let p38 := prodP p37 p27
  let p39 := plus (pc (2)) (pc (0))
  let p40 := prodP (pc (2)) p39
  let p41 := prodP p40 p19
  let p42 := minus p38 p41
  let p43 := prodP (pc (2)) p42
  let p44 := prodP p43 p22
  let p45 := prodP (pc (4*(k:Int))) p2
  let p46 := plus p45 p22
  let p47 := prodP (pc (-12*(w.center:Int))) p7
  let p48 := plus p46 p47
  let p49 := prodP p44 p48
  let p50 := plus p31 p49
  let p51 := plus (pc (0)) (pc (0))
  let p52 := prodP (pc (4)) p51
  let p53 := prodP p52 p19
  let p54 := sqP p37
  let p55 := minus p53 p54
  let p56 := sqP p48
  let p57 := prodP p55 p56
  let p58 := plus p50 p57
  let p59 := prodP p39 p27
  let p60 := prodP (pc (2)) p0
  let p61 := prodP p60 p37
  let p62 := minus p59 p61
  let p63 := prodP (pc (2)) p62
  let p64 := prodP p63 p22
  let p65 := sqP p2
  let p66 := prodP (pc (4*(k:Int)^2)) p65
  let p67 := prodP (pc (-8*(k:Int)^2)) p3
  let p68 := prodP p67 py
  let p69 := plus p66 p68
  let p70 := prodP (pc (-24*(w.center:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) p2
  let p71 := prodP p70 p7
  let p72 := plus p69 p71
  let p73 := prodP (pc (-24*(w.center:Int)*(k:Int))) px
  let p74 := prodP p73 p11
  let p75 := plus p72 p74
  let p76 := prodP p64 p75
  let p77 := plus p58 p76
  let p78 := prodP p39 p37
  let p79 := prodP (pc (2)) p51
  let p80 := prodP p79 p27
  let p81 := minus p78 p80
  let p82 := prodP (pc (2)) p81
  let p83 := prodP p82 p48
  let p84 := prodP p83 p75
  let p85 := plus p77 p84
  let p86 := prodP p52 p0
  let p87 := sqP p39
  let p88 := minus p86 p87
  let p89 := sqP p75
  let p90 := prodP p88 p89
  let p91 := plus p85 p90
  let p92 := prodP (pc (4)) (pc (0))
  let p93 := prodP p92 p13
  let p94 := sqP p24
  let p95 := minus p93 p94
  let p96 := prodP p95 p30
  let p97 := prodP p35 p24
  let p98 := prodP (pc (2)) (pc (2))
  let p99 := prodP p98 p13
  let p100 := minus p97 p99
  let p101 := prodP (pc (2)) p100
  let p102 := prodP p101 p22
  let p103 := prodP p102 p48
  let p104 := plus p96 p103
  let p105 := sqP p35
  let p106 := minus p93 p105
  let p107 := prodP p106 p56
  let p108 := plus p104 p107
  let p109 := prodP (pc (2)) p24
  let p110 := prodP (pc (2)) (pc (0))
  let p111 := prodP p110 p35
  let p112 := minus p109 p111
  let p113 := prodP (pc (2)) p112
  let p114 := prodP p113 p22
  let p115 := prodP p114 p75
  let p116 := plus p108 p115
  let p117 := prodP (pc (2)) p35
  let p118 := prodP p110 p24
  let p119 := minus p117 p118
  let p120 := prodP (pc (2)) p119
  let p121 := prodP p120 p48
  let p122 := prodP p121 p75
  let p123 := plus p116 p122
  let p124 := prodP p92 (pc (0))
  let p125 := sqP (pc (2))
  let p126 := minus p124 p125
  let p127 := prodP p126 p89
  let p128 := plus p123 p127
  let p129 := minus p91 p128
  let p130 := prodP (pc (4)) (pc (1))
  let p131 := prodP p130 p18
  let p132 := sqP p26
  let p133 := minus p131 p132
  let p134 := prodP p133 p30
  let p135 := prodP p36 p26
  let p136 := prodP p110 p18
  let p137 := minus p135 p136
  let p138 := prodP (pc (2)) p137
  let p139 := prodP p138 p22
  let p140 := prodP p139 p48
  let p141 := plus p134 p140
  let p142 := prodP p92 p18
  let p143 := sqP p36
  let p144 := minus p142 p143
  let p145 := prodP p144 p56
  let p146 := plus p141 p145
  let p147 := prodP (pc (0)) p26
  let p148 := prodP (pc (2)) (pc (1))
  let p149 := prodP p148 p36
  let p150 := minus p147 p149
  let p151 := prodP (pc (2)) p150
  let p152 := prodP p151 p22
  let p153 := prodP p152 p75
  let p154 := plus p146 p153
  let p155 := prodP (pc (0)) p36
  let p156 := prodP p110 p26
  let p157 := minus p155 p156
  let p158 := prodP (pc (2)) p157
  let p159 := prodP p158 p48
  let p160 := prodP p159 p75
  let p161 := plus p154 p160
  let p162 := prodP p92 (pc (1))
  let p163 := sqP (pc (0))
  let p164 := minus p162 p163
  let p165 := prodP p164 p89
  let p166 := plus p161 p165
  let p167 := minus p129 p166
  let p168 := sqP p167
  let p169 := prodP (pc (4)) p128
  let p170 := prodP p169 p166
  let p171 := minus p168 p170
  p171

theorem projectP31101 (k : Nat) (w : Five) :
    Projected k w P3 ⟨true,true,false,true⟩ 16 (packetP31101 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP311010 k w x y).at3 X Y 1=0 := by
    simp [eP311010,Conic.at3] <;> grind
  have h1 : (eP311011 k w x y).at3 X Y 1=0 := by
    simp [eP311011,Conic.at3] <;> grind
  have h2 : (eP311012 k w x y).at3 X Y 1=0 := by
    simp [eP311012,Line.at3] <;> grind
  have root := pencil (by decide : (1:Int)≠0) h2 h0 h1
  have b0 := ta (tc x y (0)) (tc x y (1))
  have b1 := tm (tc x y (4)) b0
  have b2 := tq (tx x y)
  have b3 := tm b2 (tx x y)
  have b4 := tm (tc x y (-16*(k:Int)^2)) b3
  have b5 := tm b4 (ty x y)
  have b6 := tm (tc x y (48*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) b2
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
  have b21 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b22 := tm b21 (ty x y)
  have b23 := tm (tc x y (12*(w.center:Int))) b7
  have b24 := ta b22 b23
  have b25 := tm (tc x y (8*(k:Int))) (tx x y)
  have b26 := tm b25 (ty x y)
  have b27 := ta b24 b26
  have b28 := tq b27
  have b29 := ts b20 b28
  have b30 := tq b22
  have b31 := tm b29 b30
  have b32 := tm (tc x y (8*(k:Int))) b2
  have b33 := tm (tc x y (4*(k:Int))) (tx x y)
  have b34 := tm b33 (ty x y)
  have b35 := ta b32 b34
  have b36 := tm (tc x y (-4*(k:Int))) b2
  have b37 := ta b35 b36
  have b38 := tm b37 b27
  have b39 := ta (tc x y (2)) (tc x y (0))
  have b40 := tm (tc x y (2)) b39
  have b41 := tm b40 b19
  have b42 := ts b38 b41
  have b43 := tm (tc x y (2)) b42
  have b44 := tm b43 b22
  have b45 := tm (tc x y (4*(k:Int))) b2
  have b46 := ta b45 b22
  have b47 := tm (tc x y (-12*(w.center:Int))) b7
  have b48 := ta b46 b47
  have b49 := tm b44 b48
  have b50 := ta b31 b49
  have b51 := ta (tc x y (0)) (tc x y (0))
  have b52 := tm (tc x y (4)) b51
  have b53 := tm b52 b19
  have b54 := tq b37
  have b55 := ts b53 b54
  have b56 := tq b48
  have b57 := tm b55 b56
  have b58 := ta b50 b57
  have b59 := tm b39 b27
  have b60 := tm (tc x y (2)) b0
  have b61 := tm b60 b37
  have b62 := ts b59 b61
  have b63 := tm (tc x y (2)) b62
  have b64 := tm b63 b22
  have b65 := tq b2
  have b66 := tm (tc x y (4*(k:Int)^2)) b65
  have b67 := tm (tc x y (-8*(k:Int)^2)) b3
  have b68 := tm b67 (ty x y)
  have b69 := ta b66 b68
  have b70 := tm (tc x y (-24*(w.center:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) b2
  have b71 := tm b70 b7
  have b72 := ta b69 b71
  have b73 := tm (tc x y (-24*(w.center:Int)*(k:Int))) (tx x y)
  have b74 := tm b73 b11
  have b75 := ta b72 b74
  have b76 := tm b64 b75
  have b77 := ta b58 b76
  have b78 := tm b39 b37
  have b79 := tm (tc x y (2)) b51
  have b80 := tm b79 b27
  have b81 := ts b78 b80
  have b82 := tm (tc x y (2)) b81
  have b83 := tm b82 b48
  have b84 := tm b83 b75
  have b85 := ta b77 b84
  have b86 := tm b52 b0
  have b87 := tq b39
  have b88 := ts b86 b87
  have b89 := tq b75
  have b90 := tm b88 b89
  have b91 := ta b85 b90
  have b92 := tm (tc x y (4)) (tc x y (0))
  have b93 := tm b92 b13
  have b94 := tq b24
  have b95 := ts b93 b94
  have b96 := tm b95 b30
  have b97 := tm b35 b24
  have b98 := tm (tc x y (2)) (tc x y (2))
  have b99 := tm b98 b13
  have b100 := ts b97 b99
  have b101 := tm (tc x y (2)) b100
  have b102 := tm b101 b22
  have b103 := tm b102 b48
  have b104 := ta b96 b103
  have b105 := tq b35
  have b106 := ts b93 b105
  have b107 := tm b106 b56
  have b108 := ta b104 b107
  have b109 := tm (tc x y (2)) b24
  have b110 := tm (tc x y (2)) (tc x y (0))
  have b111 := tm b110 b35
  have b112 := ts b109 b111
  have b113 := tm (tc x y (2)) b112
  have b114 := tm b113 b22
  have b115 := tm b114 b75
  have b116 := ta b108 b115
  have b117 := tm (tc x y (2)) b35
  have b118 := tm b110 b24
  have b119 := ts b117 b118
  have b120 := tm (tc x y (2)) b119
  have b121 := tm b120 b48
  have b122 := tm b121 b75
  have b123 := ta b116 b122
  have b124 := tm b92 (tc x y (0))
  have b125 := tq (tc x y (2))
  have b126 := ts b124 b125
  have b127 := tm b126 b89
  have b128 := ta b123 b127
  have b129 := ts b91 b128
  have b130 := tm (tc x y (4)) (tc x y (1))
  have b131 := tm b130 b18
  have b132 := tq b26
  have b133 := ts b131 b132
  have b134 := tm b133 b30
  have b135 := tm b36 b26
  have b136 := tm b110 b18
  have b137 := ts b135 b136
  have b138 := tm (tc x y (2)) b137
  have b139 := tm b138 b22
  have b140 := tm b139 b48
  have b141 := ta b134 b140
  have b142 := tm b92 b18
  have b143 := tq b36
  have b144 := ts b142 b143
  have b145 := tm b144 b56
  have b146 := ta b141 b145
  have b147 := tm (tc x y (0)) b26
  have b148 := tm (tc x y (2)) (tc x y (1))
  have b149 := tm b148 b36
  have b150 := ts b147 b149
  have b151 := tm (tc x y (2)) b150
  have b152 := tm b151 b22
  have b153 := tm b152 b75
  have b154 := ta b146 b153
  have b155 := tm (tc x y (0)) b36
  have b156 := tm b110 b26
  have b157 := ts b155 b156
  have b158 := tm (tc x y (2)) b157
  have b159 := tm b158 b48
  have b160 := tm b159 b75
  have b161 := ta b154 b160
  have b162 := tm b92 (tc x y (1))
  have b163 := tq (tc x y (0))
  have b164 := ts b162 b163
  have b165 := tm b164 b89
  have b166 := ta b161 b165
  have b167 := ts b129 b166
  have b168 := tq b167
  have b169 := tm (tc x y (4)) b128
  have b170 := tm b169 b166
  have b171 := ts b168 b170
  rw [← root]
  exact b171
#print axioms projectP31101

end Gate66
