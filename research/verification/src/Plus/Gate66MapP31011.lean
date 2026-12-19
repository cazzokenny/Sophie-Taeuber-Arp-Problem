import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP310110 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (1),
    (((-4*(k:Int))*x)*y),
    (((4*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((((4*(k:Int)^2)*((x^2)^2))+(((-16*(k:Int)^2)*((x^2)*x))*y))+(((8*(k:Int)^2 - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))⟩
private def eP310111 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (-2),
    (-2),
    (((-4*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y)),
    (((-4*(k:Int))*(x^2))+((-12*(w.center:Int))*(y^2))),
    (((((-4*(k:Int)^2)*((x^2)^2))+(((8*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.center:Int)*(k:Int) + 4*(k:Int)^2 - 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((-24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eP310112 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((4*(k:Int))*(x^2)),
    (((4*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((((4*(k:Int)^2)*((x^2)^2))+(((-8*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩

def packetP31011 (k : Nat) (w : Five) : Packet :=
  let p0 := plus (pc (1)) (pc (-2))
  let p1 := prodP (pc (4)) p0
  let p2 := sqP px
  let p3 := sqP p2
  let p4 := prodP (pc (4*(k:Int)^2)) p3
  let p5 := prodP p2 px
  let p6 := prodP (pc (-16*(k:Int)^2)) p5
  let p7 := prodP p6 py
  let p8 := plus p4 p7
  let p9 := prodP (pc (8*(k:Int)^2 - 24*(k:Int)*(w.top:Int))) p2
  let p10 := sqP py
  let p11 := prodP p9 p10
  let p12 := plus p8 p11
  let p13 := prodP (pc (-4*(k:Int)^2)) p3
  let p14 := prodP (pc (8*(k:Int)^2)) p5
  let p15 := prodP p14 py
  let p16 := plus p13 p15
  let p17 := prodP (pc (-24*(w.center:Int)*(k:Int) + 4*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) p2
  let p18 := prodP p17 p10
  let p19 := plus p16 p18
  let p20 := prodP (pc (-24*(w.center:Int)*(k:Int))) px
  let p21 := prodP p10 py
  let p22 := prodP p20 p21
  let p23 := plus p19 p22
  let p24 := plus p12 p23
  let p25 := prodP p1 p24
  let p26 := prodP (pc (4*(k:Int))) p2
  let p27 := prodP (pc (-8*(k:Int))) px
  let p28 := prodP p27 py
  let p29 := plus p26 p28
  let p30 := prodP (pc (-4*(k:Int))) p2
  let p31 := prodP (pc (-12*(w.center:Int))) p10
  let p32 := plus p30 p31
  let p33 := plus p29 p32
  let p34 := sqP p33
  let p35 := minus p25 p34
  let p36 := sqP p26
  let p37 := prodP p35 p36
  let p38 := prodP (pc (-4*(k:Int))) px
  let p39 := prodP p38 py
  let p40 := plus p30 p39
  let p41 := plus p39 p40
  let p42 := prodP p41 p33
  let p43 := plus (pc (0)) (pc (-2))
  let p44 := prodP (pc (2)) p43
  let p45 := prodP p44 p24
  let p46 := minus p42 p45
  let p47 := prodP (pc (2)) p46
  let p48 := prodP p47 p26
  let p49 := prodP p48 p29
  let p50 := plus p37 p49
  let p51 := plus (pc (-1)) (pc (0))
  let p52 := prodP (pc (4)) p51
  let p53 := prodP p52 p24
  let p54 := sqP p41
  let p55 := minus p53 p54
  let p56 := sqP p29
  let p57 := prodP p55 p56
  let p58 := plus p50 p57
  let p59 := prodP p43 p33
  let p60 := prodP (pc (2)) p0
  let p61 := prodP p60 p41
  let p62 := minus p59 p61
  let p63 := prodP (pc (2)) p62
  let p64 := prodP p63 p26
  let p65 := prodP (pc (-8*(k:Int)^2)) p5
  let p66 := prodP p65 py
  let p67 := plus p4 p66
  let p68 := prodP (pc (24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p2
  let p69 := prodP p68 p10
  let p70 := plus p67 p69
  let p71 := prodP p64 p70
  let p72 := plus p58 p71
  let p73 := prodP p43 p41
  let p74 := prodP (pc (2)) p51
  let p75 := prodP p74 p33
  let p76 := minus p73 p75
  let p77 := prodP (pc (2)) p76
  let p78 := prodP p77 p29
  let p79 := prodP p78 p70
  let p80 := plus p72 p79
  let p81 := prodP p52 p0
  let p82 := sqP p43
  let p83 := minus p81 p82
  let p84 := sqP p70
  let p85 := prodP p83 p84
  let p86 := plus p80 p85
  let p87 := prodP (pc (4)) (pc (1))
  let p88 := prodP p87 p12
  let p89 := minus p88 p56
  let p90 := prodP p89 p36
  let p91 := prodP p39 p29
  let p92 := prodP (pc (2)) (pc (0))
  let p93 := prodP p92 p12
  let p94 := minus p91 p93
  let p95 := prodP (pc (2)) p94
  let p96 := prodP p95 p26
  let p97 := prodP p96 p29
  let p98 := plus p90 p97
  let p99 := prodP (pc (4)) (pc (-1))
  let p100 := prodP p99 p12
  let p101 := sqP p39
  let p102 := minus p100 p101
  let p103 := prodP p102 p56
  let p104 := plus p98 p103
  let p105 := prodP (pc (0)) p29
  let p106 := prodP (pc (2)) (pc (1))
  let p107 := prodP p106 p39
  let p108 := minus p105 p107
  let p109 := prodP (pc (2)) p108
  let p110 := prodP p109 p26
  let p111 := prodP p110 p70
  let p112 := plus p104 p111
  let p113 := prodP (pc (0)) p39
  let p114 := prodP (pc (2)) (pc (-1))
  let p115 := prodP p114 p29
  let p116 := minus p113 p115
  let p117 := prodP (pc (2)) p116
  let p118 := prodP p117 p29
  let p119 := prodP p118 p70
  let p120 := plus p112 p119
  let p121 := prodP p99 (pc (1))
  let p122 := sqP (pc (0))
  let p123 := minus p121 p122
  let p124 := prodP p123 p84
  let p125 := plus p120 p124
  let p126 := minus p86 p125
  let p127 := prodP (pc (4)) (pc (-2))
  let p128 := prodP p127 p23
  let p129 := sqP p32
  let p130 := minus p128 p129
  let p131 := prodP p130 p36
  let p132 := prodP p40 p32
  let p133 := prodP (pc (2)) (pc (-2))
  let p134 := prodP p133 p23
  let p135 := minus p132 p134
  let p136 := prodP (pc (2)) p135
  let p137 := prodP p136 p26
  let p138 := prodP p137 p29
  let p139 := plus p131 p138
  let p140 := prodP (pc (4)) (pc (0))
  let p141 := prodP p140 p23
  let p142 := sqP p40
  let p143 := minus p141 p142
  let p144 := prodP p143 p56
  let p145 := plus p139 p144
  let p146 := prodP (pc (-2)) p32
  let p147 := prodP p133 p40
  let p148 := minus p146 p147
  let p149 := prodP (pc (2)) p148
  let p150 := prodP p149 p26
  let p151 := prodP p150 p70
  let p152 := plus p145 p151
  let p153 := prodP (pc (-2)) p40
  let p154 := prodP p92 p32
  let p155 := minus p153 p154
  let p156 := prodP (pc (2)) p155
  let p157 := prodP p156 p29
  let p158 := prodP p157 p70
  let p159 := plus p152 p158
  let p160 := prodP p140 (pc (-2))
  let p161 := sqP (pc (-2))
  let p162 := minus p160 p161
  let p163 := prodP p162 p84
  let p164 := plus p159 p163
  let p165 := minus p126 p164
  let p166 := sqP p165
  let p167 := prodP (pc (4)) p125
  let p168 := prodP p167 p164
  let p169 := minus p166 p168
  p169

theorem projectP31011 (k : Nat) (w : Five) :
    Projected k w P3 ⟨true,false,true,true⟩ 16 (packetP31011 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP310110 k w x y).at3 X Y 1=0 := by
    simp [eP310110,Conic.at3] <;> grind
  have h1 : (eP310111 k w x y).at3 X Y 1=0 := by
    simp [eP310111,Conic.at3] <;> grind
  have h2 : (eP310112 k w x y).at3 X Y 1=0 := by
    simp [eP310112,Line.at3] <;> grind
  have root := pencil (by decide : (1:Int)≠0) h2 h0 h1
  have b0 := ta (tc x y (1)) (tc x y (-2))
  have b1 := tm (tc x y (4)) b0
  have b2 := tq (tx x y)
  have b3 := tq b2
  have b4 := tm (tc x y (4*(k:Int)^2)) b3
  have b5 := tm b2 (tx x y)
  have b6 := tm (tc x y (-16*(k:Int)^2)) b5
  have b7 := tm b6 (ty x y)
  have b8 := ta b4 b7
  have b9 := tm (tc x y (8*(k:Int)^2 - 24*(k:Int)*(w.top:Int))) b2
  have b10 := tq (ty x y)
  have b11 := tm b9 b10
  have b12 := ta b8 b11
  have b13 := tm (tc x y (-4*(k:Int)^2)) b3
  have b14 := tm (tc x y (8*(k:Int)^2)) b5
  have b15 := tm b14 (ty x y)
  have b16 := ta b13 b15
  have b17 := tm (tc x y (-24*(w.center:Int)*(k:Int) + 4*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) b2
  have b18 := tm b17 b10
  have b19 := ta b16 b18
  have b20 := tm (tc x y (-24*(w.center:Int)*(k:Int))) (tx x y)
  have b21 := tm b10 (ty x y)
  have b22 := tm b20 b21
  have b23 := ta b19 b22
  have b24 := ta b12 b23
  have b25 := tm b1 b24
  have b26 := tm (tc x y (4*(k:Int))) b2
  have b27 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b28 := tm b27 (ty x y)
  have b29 := ta b26 b28
  have b30 := tm (tc x y (-4*(k:Int))) b2
  have b31 := tm (tc x y (-12*(w.center:Int))) b10
  have b32 := ta b30 b31
  have b33 := ta b29 b32
  have b34 := tq b33
  have b35 := ts b25 b34
  have b36 := tq b26
  have b37 := tm b35 b36
  have b38 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b39 := tm b38 (ty x y)
  have b40 := ta b30 b39
  have b41 := ta b39 b40
  have b42 := tm b41 b33
  have b43 := ta (tc x y (0)) (tc x y (-2))
  have b44 := tm (tc x y (2)) b43
  have b45 := tm b44 b24
  have b46 := ts b42 b45
  have b47 := tm (tc x y (2)) b46
  have b48 := tm b47 b26
  have b49 := tm b48 b29
  have b50 := ta b37 b49
  have b51 := ta (tc x y (-1)) (tc x y (0))
  have b52 := tm (tc x y (4)) b51
  have b53 := tm b52 b24
  have b54 := tq b41
  have b55 := ts b53 b54
  have b56 := tq b29
  have b57 := tm b55 b56
  have b58 := ta b50 b57
  have b59 := tm b43 b33
  have b60 := tm (tc x y (2)) b0
  have b61 := tm b60 b41
  have b62 := ts b59 b61
  have b63 := tm (tc x y (2)) b62
  have b64 := tm b63 b26
  have b65 := tm (tc x y (-8*(k:Int)^2)) b5
  have b66 := tm b65 (ty x y)
  have b67 := ta b4 b66
  have b68 := tm (tc x y (24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b2
  have b69 := tm b68 b10
  have b70 := ta b67 b69
  have b71 := tm b64 b70
  have b72 := ta b58 b71
  have b73 := tm b43 b41
  have b74 := tm (tc x y (2)) b51
  have b75 := tm b74 b33
  have b76 := ts b73 b75
  have b77 := tm (tc x y (2)) b76
  have b78 := tm b77 b29
  have b79 := tm b78 b70
  have b80 := ta b72 b79
  have b81 := tm b52 b0
  have b82 := tq b43
  have b83 := ts b81 b82
  have b84 := tq b70
  have b85 := tm b83 b84
  have b86 := ta b80 b85
  have b87 := tm (tc x y (4)) (tc x y (1))
  have b88 := tm b87 b12
  have b89 := ts b88 b56
  have b90 := tm b89 b36
  have b91 := tm b39 b29
  have b92 := tm (tc x y (2)) (tc x y (0))
  have b93 := tm b92 b12
  have b94 := ts b91 b93
  have b95 := tm (tc x y (2)) b94
  have b96 := tm b95 b26
  have b97 := tm b96 b29
  have b98 := ta b90 b97
  have b99 := tm (tc x y (4)) (tc x y (-1))
  have b100 := tm b99 b12
  have b101 := tq b39
  have b102 := ts b100 b101
  have b103 := tm b102 b56
  have b104 := ta b98 b103
  have b105 := tm (tc x y (0)) b29
  have b106 := tm (tc x y (2)) (tc x y (1))
  have b107 := tm b106 b39
  have b108 := ts b105 b107
  have b109 := tm (tc x y (2)) b108
  have b110 := tm b109 b26
  have b111 := tm b110 b70
  have b112 := ta b104 b111
  have b113 := tm (tc x y (0)) b39
  have b114 := tm (tc x y (2)) (tc x y (-1))
  have b115 := tm b114 b29
  have b116 := ts b113 b115
  have b117 := tm (tc x y (2)) b116
  have b118 := tm b117 b29
  have b119 := tm b118 b70
  have b120 := ta b112 b119
  have b121 := tm b99 (tc x y (1))
  have b122 := tq (tc x y (0))
  have b123 := ts b121 b122
  have b124 := tm b123 b84
  have b125 := ta b120 b124
  have b126 := ts b86 b125
  have b127 := tm (tc x y (4)) (tc x y (-2))
  have b128 := tm b127 b23
  have b129 := tq b32
  have b130 := ts b128 b129
  have b131 := tm b130 b36
  have b132 := tm b40 b32
  have b133 := tm (tc x y (2)) (tc x y (-2))
  have b134 := tm b133 b23
  have b135 := ts b132 b134
  have b136 := tm (tc x y (2)) b135
  have b137 := tm b136 b26
  have b138 := tm b137 b29
  have b139 := ta b131 b138
  have b140 := tm (tc x y (4)) (tc x y (0))
  have b141 := tm b140 b23
  have b142 := tq b40
  have b143 := ts b141 b142
  have b144 := tm b143 b56
  have b145 := ta b139 b144
  have b146 := tm (tc x y (-2)) b32
  have b147 := tm b133 b40
  have b148 := ts b146 b147
  have b149 := tm (tc x y (2)) b148
  have b150 := tm b149 b26
  have b151 := tm b150 b70
  have b152 := ta b145 b151
  have b153 := tm (tc x y (-2)) b40
  have b154 := tm b92 b32
  have b155 := ts b153 b154
  have b156 := tm (tc x y (2)) b155
  have b157 := tm b156 b29
  have b158 := tm b157 b70
  have b159 := ta b152 b158
  have b160 := tm b140 (tc x y (-2))
  have b161 := tq (tc x y (-2))
  have b162 := ts b160 b161
  have b163 := tm b162 b84
  have b164 := ta b159 b163
  have b165 := ts b126 b164
  have b166 := tq b165
  have b167 := tm (tc x y (4)) b125
  have b168 := tm b167 b164
  have b169 := ts b166 b168
  rw [← root]
  exact b169
#print axioms projectP31011

end Gate66
