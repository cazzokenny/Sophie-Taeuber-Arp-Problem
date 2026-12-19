import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP300100 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (0),
    ((((4*(k:Int))*x)*y)+((-12*(w.center:Int))*(y^2))),
    (((8*(k:Int))*x)*y),
    (((((-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩
private def eP300101 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (0),
    (1),
    ((4*(k:Int))*(x^2)),
    (((4*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((((4*(k:Int)^2)*((x^2)^2))+(((-8*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eP300102 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((((4*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((8*(k:Int))*x)*y),
    ((((((8*(k:Int)^2)*((x^2)*x))*y)+(((24*(w.center:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int) + 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩

def packetP30010 (k : Nat) (w : Five) : Packet :=
  let p0 := plus (pc (0)) (pc (1))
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
  let p14 := prodP (pc (4*(k:Int)^2)) p13
  let p15 := prodP p2 px
  let p16 := prodP (pc (-8*(k:Int)^2)) p15
  let p17 := prodP p16 py
  let p18 := plus p14 p17
  let p19 := prodP (pc (24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p2
  let p20 := prodP p19 p4
  let p21 := plus p18 p20
  let p22 := plus p12 p21
  let p23 := prodP p1 p22
  let p24 := prodP (pc (8*(k:Int))) px
  let p25 := prodP p24 py
  let p26 := prodP (pc (4*(k:Int))) p2
  let p27 := prodP (pc (-8*(k:Int))) px
  let p28 := prodP p27 py
  let p29 := plus p26 p28
  let p30 := plus p25 p29
  let p31 := sqP p30
  let p32 := minus p23 p31
  let p33 := plus p26 p25
  let p34 := prodP (pc (-12*(w.center:Int))) p4
  let p35 := plus p33 p34
  let p36 := sqP p35
  let p37 := prodP p32 p36
  let p38 := prodP (pc (4*(k:Int))) px
  let p39 := prodP p38 py
  let p40 := plus p39 p34
  let p41 := plus p40 p26
  let p42 := prodP p41 p30
  let p43 := plus (pc (0)) (pc (0))
  let p44 := prodP (pc (2)) p43
  let p45 := prodP p44 p22
  let p46 := minus p42 p45
  let p47 := prodP (pc (2)) p46
  let p48 := prodP p47 p35
  let p49 := prodP p48 p25
  let p50 := plus p37 p49
  let p51 := plus (pc (-1)) (pc (0))
  let p52 := prodP (pc (4)) p51
  let p53 := prodP p52 p22
  let p54 := sqP p41
  let p55 := minus p53 p54
  let p56 := sqP p25
  let p57 := prodP p55 p56
  let p58 := plus p50 p57
  let p59 := prodP p43 p30
  let p60 := prodP (pc (2)) p0
  let p61 := prodP p60 p41
  let p62 := minus p59 p61
  let p63 := prodP (pc (2)) p62
  let p64 := prodP p63 p35
  let p65 := prodP (pc (8*(k:Int)^2)) p15
  let p66 := prodP p65 py
  let p67 := prodP (pc (24*(w.center:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int) + 24*(k:Int)*(w.top:Int))) p2
  let p68 := prodP p67 p4
  let p69 := plus p66 p68
  let p70 := plus p69 p8
  let p71 := plus p70 p11
  let p72 := prodP p64 p71
  let p73 := plus p58 p72
  let p74 := prodP p43 p41
  let p75 := prodP (pc (2)) p51
  let p76 := prodP p75 p30
  let p77 := minus p74 p76
  let p78 := prodP (pc (2)) p77
  let p79 := prodP p78 p25
  let p80 := prodP p79 p71
  let p81 := plus p73 p80
  let p82 := prodP p52 p0
  let p83 := sqP p43
  let p84 := minus p82 p83
  let p85 := sqP p71
  let p86 := prodP p84 p85
  let p87 := plus p81 p86
  let p88 := prodP (pc (4)) (pc (0))
  let p89 := prodP p88 p12
  let p90 := minus p89 p56
  let p91 := prodP p90 p36
  let p92 := prodP p40 p25
  let p93 := prodP (pc (2)) (pc (0))
  let p94 := prodP p93 p12
  let p95 := minus p92 p94
  let p96 := prodP (pc (2)) p95
  let p97 := prodP p96 p35
  let p98 := prodP p97 p25
  let p99 := plus p91 p98
  let p100 := prodP (pc (4)) (pc (-1))
  let p101 := prodP p100 p12
  let p102 := sqP p40
  let p103 := minus p101 p102
  let p104 := prodP p103 p56
  let p105 := plus p99 p104
  let p106 := prodP (pc (0)) p25
  let p107 := prodP p93 p40
  let p108 := minus p106 p107
  let p109 := prodP (pc (2)) p108
  let p110 := prodP p109 p35
  let p111 := prodP p110 p71
  let p112 := plus p105 p111
  let p113 := prodP (pc (0)) p40
  let p114 := prodP (pc (2)) (pc (-1))
  let p115 := prodP p114 p25
  let p116 := minus p113 p115
  let p117 := prodP (pc (2)) p116
  let p118 := prodP p117 p25
  let p119 := prodP p118 p71
  let p120 := plus p112 p119
  let p121 := prodP p100 (pc (0))
  let p122 := sqP (pc (0))
  let p123 := minus p121 p122
  let p124 := prodP p123 p85
  let p125 := plus p120 p124
  let p126 := minus p87 p125
  let p127 := prodP (pc (4)) (pc (1))
  let p128 := prodP p127 p21
  let p129 := sqP p29
  let p130 := minus p128 p129
  let p131 := prodP p130 p36
  let p132 := prodP p26 p29
  let p133 := prodP p93 p21
  let p134 := minus p132 p133
  let p135 := prodP (pc (2)) p134
  let p136 := prodP p135 p35
  let p137 := prodP p136 p25
  let p138 := plus p131 p137
  let p139 := prodP p88 p21
  let p140 := sqP p26
  let p141 := minus p139 p140
  let p142 := prodP p141 p56
  let p143 := plus p138 p142
  let p144 := prodP (pc (0)) p29
  let p145 := prodP (pc (2)) (pc (1))
  let p146 := prodP p145 p26
  let p147 := minus p144 p146
  let p148 := prodP (pc (2)) p147
  let p149 := prodP p148 p35
  let p150 := prodP p149 p71
  let p151 := plus p143 p150
  let p152 := prodP (pc (0)) p26
  let p153 := prodP p93 p29
  let p154 := minus p152 p153
  let p155 := prodP (pc (2)) p154
  let p156 := prodP p155 p25
  let p157 := prodP p156 p71
  let p158 := plus p151 p157
  let p159 := prodP p88 (pc (1))
  let p160 := minus p159 p122
  let p161 := prodP p160 p85
  let p162 := plus p158 p161
  let p163 := minus p126 p162
  let p164 := sqP p163
  let p165 := prodP (pc (4)) p125
  let p166 := prodP p165 p162
  let p167 := minus p164 p166
  p167

theorem projectP30010 (k : Nat) (w : Five) :
    Projected k w P3 ⟨false,false,true,false⟩ 16 (packetP30010 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP300100 k w x y).at3 X Y 1=0 := by
    simp [eP300100,Conic.at3] <;> grind
  have h1 : (eP300101 k w x y).at3 X Y 1=0 := by
    simp [eP300101,Conic.at3] <;> grind
  have h2 : (eP300102 k w x y).at3 X Y 1=0 := by
    simp [eP300102,Line.at3] <;> grind
  have root := pencil (by decide : (1:Int)≠0) h2 h0 h1
  have b0 := ta (tc x y (0)) (tc x y (1))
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
  have b14 := tm (tc x y (4*(k:Int)^2)) b13
  have b15 := tm b2 (tx x y)
  have b16 := tm (tc x y (-8*(k:Int)^2)) b15
  have b17 := tm b16 (ty x y)
  have b18 := ta b14 b17
  have b19 := tm (tc x y (24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b2
  have b20 := tm b19 b4
  have b21 := ta b18 b20
  have b22 := ta b12 b21
  have b23 := tm b1 b22
  have b24 := tm (tc x y (8*(k:Int))) (tx x y)
  have b25 := tm b24 (ty x y)
  have b26 := tm (tc x y (4*(k:Int))) b2
  have b27 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b28 := tm b27 (ty x y)
  have b29 := ta b26 b28
  have b30 := ta b25 b29
  have b31 := tq b30
  have b32 := ts b23 b31
  have b33 := ta b26 b25
  have b34 := tm (tc x y (-12*(w.center:Int))) b4
  have b35 := ta b33 b34
  have b36 := tq b35
  have b37 := tm b32 b36
  have b38 := tm (tc x y (4*(k:Int))) (tx x y)
  have b39 := tm b38 (ty x y)
  have b40 := ta b39 b34
  have b41 := ta b40 b26
  have b42 := tm b41 b30
  have b43 := ta (tc x y (0)) (tc x y (0))
  have b44 := tm (tc x y (2)) b43
  have b45 := tm b44 b22
  have b46 := ts b42 b45
  have b47 := tm (tc x y (2)) b46
  have b48 := tm b47 b35
  have b49 := tm b48 b25
  have b50 := ta b37 b49
  have b51 := ta (tc x y (-1)) (tc x y (0))
  have b52 := tm (tc x y (4)) b51
  have b53 := tm b52 b22
  have b54 := tq b41
  have b55 := ts b53 b54
  have b56 := tq b25
  have b57 := tm b55 b56
  have b58 := ta b50 b57
  have b59 := tm b43 b30
  have b60 := tm (tc x y (2)) b0
  have b61 := tm b60 b41
  have b62 := ts b59 b61
  have b63 := tm (tc x y (2)) b62
  have b64 := tm b63 b35
  have b65 := tm (tc x y (8*(k:Int)^2)) b15
  have b66 := tm b65 (ty x y)
  have b67 := tm (tc x y (24*(w.center:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int) + 24*(k:Int)*(w.top:Int))) b2
  have b68 := tm b67 b4
  have b69 := ta b66 b68
  have b70 := ta b69 b8
  have b71 := ta b70 b11
  have b72 := tm b64 b71
  have b73 := ta b58 b72
  have b74 := tm b43 b41
  have b75 := tm (tc x y (2)) b51
  have b76 := tm b75 b30
  have b77 := ts b74 b76
  have b78 := tm (tc x y (2)) b77
  have b79 := tm b78 b25
  have b80 := tm b79 b71
  have b81 := ta b73 b80
  have b82 := tm b52 b0
  have b83 := tq b43
  have b84 := ts b82 b83
  have b85 := tq b71
  have b86 := tm b84 b85
  have b87 := ta b81 b86
  have b88 := tm (tc x y (4)) (tc x y (0))
  have b89 := tm b88 b12
  have b90 := ts b89 b56
  have b91 := tm b90 b36
  have b92 := tm b40 b25
  have b93 := tm (tc x y (2)) (tc x y (0))
  have b94 := tm b93 b12
  have b95 := ts b92 b94
  have b96 := tm (tc x y (2)) b95
  have b97 := tm b96 b35
  have b98 := tm b97 b25
  have b99 := ta b91 b98
  have b100 := tm (tc x y (4)) (tc x y (-1))
  have b101 := tm b100 b12
  have b102 := tq b40
  have b103 := ts b101 b102
  have b104 := tm b103 b56
  have b105 := ta b99 b104
  have b106 := tm (tc x y (0)) b25
  have b107 := tm b93 b40
  have b108 := ts b106 b107
  have b109 := tm (tc x y (2)) b108
  have b110 := tm b109 b35
  have b111 := tm b110 b71
  have b112 := ta b105 b111
  have b113 := tm (tc x y (0)) b40
  have b114 := tm (tc x y (2)) (tc x y (-1))
  have b115 := tm b114 b25
  have b116 := ts b113 b115
  have b117 := tm (tc x y (2)) b116
  have b118 := tm b117 b25
  have b119 := tm b118 b71
  have b120 := ta b112 b119
  have b121 := tm b100 (tc x y (0))
  have b122 := tq (tc x y (0))
  have b123 := ts b121 b122
  have b124 := tm b123 b85
  have b125 := ta b120 b124
  have b126 := ts b87 b125
  have b127 := tm (tc x y (4)) (tc x y (1))
  have b128 := tm b127 b21
  have b129 := tq b29
  have b130 := ts b128 b129
  have b131 := tm b130 b36
  have b132 := tm b26 b29
  have b133 := tm b93 b21
  have b134 := ts b132 b133
  have b135 := tm (tc x y (2)) b134
  have b136 := tm b135 b35
  have b137 := tm b136 b25
  have b138 := ta b131 b137
  have b139 := tm b88 b21
  have b140 := tq b26
  have b141 := ts b139 b140
  have b142 := tm b141 b56
  have b143 := ta b138 b142
  have b144 := tm (tc x y (0)) b29
  have b145 := tm (tc x y (2)) (tc x y (1))
  have b146 := tm b145 b26
  have b147 := ts b144 b146
  have b148 := tm (tc x y (2)) b147
  have b149 := tm b148 b35
  have b150 := tm b149 b71
  have b151 := ta b143 b150
  have b152 := tm (tc x y (0)) b26
  have b153 := tm b93 b29
  have b154 := ts b152 b153
  have b155 := tm (tc x y (2)) b154
  have b156 := tm b155 b25
  have b157 := tm b156 b71
  have b158 := ta b151 b157
  have b159 := tm b88 (tc x y (1))
  have b160 := ts b159 b122
  have b161 := tm b160 b85
  have b162 := ta b158 b161
  have b163 := ts b126 b162
  have b164 := tq b163
  have b165 := tm (tc x y (4)) b125
  have b166 := tm b165 b162
  have b167 := ts b164 b166
  rw [← root]
  exact b167
#print axioms projectP30010

end Gate66
