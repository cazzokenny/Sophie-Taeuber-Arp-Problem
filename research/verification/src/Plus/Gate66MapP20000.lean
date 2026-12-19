import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP200000 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (2),
    (0),
    (((4*(k:Int))*x)*y),
    ((((4*(k:Int))*x)*y)+((12*(w.center:Int))*(y^2))),
    ((((-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)*(x^2))*(y^2))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eP200001 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (0),
    (-1),
    ((-4*(k:Int))*(x^2)),
    (((-4*(k:Int))*(x^2))+(((8*(k:Int))*x)*y)),
    ((((-4*(k:Int)^2)*((x^2)^2))+(((8*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 12*(k:Int)^2 - 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eP200002 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((4*(k:Int))*(x^2))+(((8*(k:Int))*x)*y)),
    ((((-4*(k:Int))*x)*y)+((12*(w.center:Int))*(y^2))),
    ((((48*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 28*(k:Int)^2 + 48*(k:Int)*(w.right:Int) + 24*(k:Int)*(w.top:Int))*(x^2))*(y^2))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetP20000 (k : Nat) (w : Five) : Packet :=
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
  let p32 := prodP (pc (4*(k:Int))) p2
  let p33 := plus p32 p27
  let p34 := sqP p33
  let p35 := prodP p31 p34
  let p36 := plus p22 p25
  let p37 := prodP p36 p29
  let p38 := plus (pc (2)) (pc (0))
  let p39 := prodP (pc (2)) p38
  let p40 := prodP p39 p19
  let p41 := minus p37 p40
  let p42 := prodP (pc (2)) p41
  let p43 := prodP p42 p33
  let p44 := prodP (pc (-4*(k:Int))) px
  let p45 := prodP p44 py
  let p46 := plus p45 p23
  let p47 := prodP p43 p46
  let p48 := plus p35 p47
  let p49 := plus (pc (0)) (pc (0))
  let p50 := prodP (pc (4)) p49
  let p51 := prodP p50 p19
  let p52 := sqP p36
  let p53 := minus p51 p52
  let p54 := sqP p46
  let p55 := prodP p53 p54
  let p56 := plus p48 p55
  let p57 := prodP p38 p29
  let p58 := prodP (pc (2)) p0
  let p59 := prodP p58 p36
  let p60 := minus p57 p59
  let p61 := prodP (pc (2)) p60
  let p62 := prodP p61 p33
  let p63 := prodP (pc (48*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 28*(k:Int)^2 + 48*(k:Int)*(w.right:Int) + 24*(k:Int)*(w.top:Int))) p2
  let p64 := prodP p63 p4
  let p65 := plus p64 p8
  let p66 := prodP p62 p65
  let p67 := plus p56 p66
  let p68 := prodP p38 p36
  let p69 := prodP (pc (2)) p49
  let p70 := prodP p69 p29
  let p71 := minus p68 p70
  let p72 := prodP (pc (2)) p71
  let p73 := prodP p72 p46
  let p74 := prodP p73 p65
  let p75 := plus p67 p74
  let p76 := prodP p50 p0
  let p77 := sqP p38
  let p78 := minus p76 p77
  let p79 := sqP p65
  let p80 := prodP p78 p79
  let p81 := plus p75 p80
  let p82 := prodP (pc (4)) (pc (0))
  let p83 := prodP p82 p9
  let p84 := sqP p24
  let p85 := minus p83 p84
  let p86 := prodP p85 p34
  let p87 := prodP p22 p24
  let p88 := prodP (pc (2)) (pc (2))
  let p89 := prodP p88 p9
  let p90 := minus p87 p89
  let p91 := prodP (pc (2)) p90
  let p92 := prodP p91 p33
  let p93 := prodP p92 p46
  let p94 := plus p86 p93
  let p95 := sqP p22
  let p96 := minus p83 p95
  let p97 := prodP p96 p54
  let p98 := plus p94 p97
  let p99 := prodP (pc (2)) p24
  let p100 := prodP (pc (2)) (pc (0))
  let p101 := prodP p100 p22
  let p102 := minus p99 p101
  let p103 := prodP (pc (2)) p102
  let p104 := prodP p103 p33
  let p105 := prodP p104 p65
  let p106 := plus p98 p105
  let p107 := prodP (pc (2)) p22
  let p108 := prodP p100 p24
  let p109 := minus p107 p108
  let p110 := prodP (pc (2)) p109
  let p111 := prodP p110 p46
  let p112 := prodP p111 p65
  let p113 := plus p106 p112
  let p114 := prodP p82 (pc (0))
  let p115 := sqP (pc (2))
  let p116 := minus p114 p115
  let p117 := prodP p116 p79
  let p118 := plus p113 p117
  let p119 := minus p81 p118
  let p120 := prodP (pc (4)) (pc (-1))
  let p121 := prodP p120 p18
  let p122 := sqP p28
  let p123 := minus p121 p122
  let p124 := prodP p123 p34
  let p125 := prodP p25 p28
  let p126 := prodP p100 p18
  let p127 := minus p125 p126
  let p128 := prodP (pc (2)) p127
  let p129 := prodP p128 p33
  let p130 := prodP p129 p46
  let p131 := plus p124 p130
  let p132 := prodP p82 p18
  let p133 := sqP p25
  let p134 := minus p132 p133
  let p135 := prodP p134 p54
  let p136 := plus p131 p135
  let p137 := prodP (pc (0)) p28
  let p138 := prodP (pc (2)) (pc (-1))
  let p139 := prodP p138 p25
  let p140 := minus p137 p139
  let p141 := prodP (pc (2)) p140
  let p142 := prodP p141 p33
  let p143 := prodP p142 p65
  let p144 := plus p136 p143
  let p145 := prodP (pc (0)) p25
  let p146 := prodP p100 p28
  let p147 := minus p145 p146
  let p148 := prodP (pc (2)) p147
  let p149 := prodP p148 p46
  let p150 := prodP p149 p65
  let p151 := plus p144 p150
  let p152 := prodP p82 (pc (-1))
  let p153 := sqP (pc (0))
  let p154 := minus p152 p153
  let p155 := prodP p154 p79
  let p156 := plus p151 p155
  let p157 := minus p119 p156
  let p158 := sqP p157
  let p159 := prodP (pc (4)) p118
  let p160 := prodP p159 p156
  let p161 := minus p158 p160
  p161

theorem projectP20000 (k : Nat) (w : Five) :
    Projected k w P2 ⟨false,false,false,false⟩ 16 (packetP20000 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP200000 k w x y).at3 X Y 1=0 := by
    simp [eP200000,Conic.at3] <;> grind
  have h1 : (eP200001 k w x y).at3 X Y 1=0 := by
    simp [eP200001,Conic.at3] <;> grind
  have h2 : (eP200002 k w x y).at3 X Y 1=0 := by
    simp [eP200002,Line.at3] <;> grind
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
  have b32 := tm (tc x y (4*(k:Int))) b2
  have b33 := ta b32 b27
  have b34 := tq b33
  have b35 := tm b31 b34
  have b36 := ta b22 b25
  have b37 := tm b36 b29
  have b38 := ta (tc x y (2)) (tc x y (0))
  have b39 := tm (tc x y (2)) b38
  have b40 := tm b39 b19
  have b41 := ts b37 b40
  have b42 := tm (tc x y (2)) b41
  have b43 := tm b42 b33
  have b44 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b45 := tm b44 (ty x y)
  have b46 := ta b45 b23
  have b47 := tm b43 b46
  have b48 := ta b35 b47
  have b49 := ta (tc x y (0)) (tc x y (0))
  have b50 := tm (tc x y (4)) b49
  have b51 := tm b50 b19
  have b52 := tq b36
  have b53 := ts b51 b52
  have b54 := tq b46
  have b55 := tm b53 b54
  have b56 := ta b48 b55
  have b57 := tm b38 b29
  have b58 := tm (tc x y (2)) b0
  have b59 := tm b58 b36
  have b60 := ts b57 b59
  have b61 := tm (tc x y (2)) b60
  have b62 := tm b61 b33
  have b63 := tm (tc x y (48*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 28*(k:Int)^2 + 48*(k:Int)*(w.right:Int) + 24*(k:Int)*(w.top:Int))) b2
  have b64 := tm b63 b4
  have b65 := ta b64 b8
  have b66 := tm b62 b65
  have b67 := ta b56 b66
  have b68 := tm b38 b36
  have b69 := tm (tc x y (2)) b49
  have b70 := tm b69 b29
  have b71 := ts b68 b70
  have b72 := tm (tc x y (2)) b71
  have b73 := tm b72 b46
  have b74 := tm b73 b65
  have b75 := ta b67 b74
  have b76 := tm b50 b0
  have b77 := tq b38
  have b78 := ts b76 b77
  have b79 := tq b65
  have b80 := tm b78 b79
  have b81 := ta b75 b80
  have b82 := tm (tc x y (4)) (tc x y (0))
  have b83 := tm b82 b9
  have b84 := tq b24
  have b85 := ts b83 b84
  have b86 := tm b85 b34
  have b87 := tm b22 b24
  have b88 := tm (tc x y (2)) (tc x y (2))
  have b89 := tm b88 b9
  have b90 := ts b87 b89
  have b91 := tm (tc x y (2)) b90
  have b92 := tm b91 b33
  have b93 := tm b92 b46
  have b94 := ta b86 b93
  have b95 := tq b22
  have b96 := ts b83 b95
  have b97 := tm b96 b54
  have b98 := ta b94 b97
  have b99 := tm (tc x y (2)) b24
  have b100 := tm (tc x y (2)) (tc x y (0))
  have b101 := tm b100 b22
  have b102 := ts b99 b101
  have b103 := tm (tc x y (2)) b102
  have b104 := tm b103 b33
  have b105 := tm b104 b65
  have b106 := ta b98 b105
  have b107 := tm (tc x y (2)) b22
  have b108 := tm b100 b24
  have b109 := ts b107 b108
  have b110 := tm (tc x y (2)) b109
  have b111 := tm b110 b46
  have b112 := tm b111 b65
  have b113 := ta b106 b112
  have b114 := tm b82 (tc x y (0))
  have b115 := tq (tc x y (2))
  have b116 := ts b114 b115
  have b117 := tm b116 b79
  have b118 := ta b113 b117
  have b119 := ts b81 b118
  have b120 := tm (tc x y (4)) (tc x y (-1))
  have b121 := tm b120 b18
  have b122 := tq b28
  have b123 := ts b121 b122
  have b124 := tm b123 b34
  have b125 := tm b25 b28
  have b126 := tm b100 b18
  have b127 := ts b125 b126
  have b128 := tm (tc x y (2)) b127
  have b129 := tm b128 b33
  have b130 := tm b129 b46
  have b131 := ta b124 b130
  have b132 := tm b82 b18
  have b133 := tq b25
  have b134 := ts b132 b133
  have b135 := tm b134 b54
  have b136 := ta b131 b135
  have b137 := tm (tc x y (0)) b28
  have b138 := tm (tc x y (2)) (tc x y (-1))
  have b139 := tm b138 b25
  have b140 := ts b137 b139
  have b141 := tm (tc x y (2)) b140
  have b142 := tm b141 b33
  have b143 := tm b142 b65
  have b144 := ta b136 b143
  have b145 := tm (tc x y (0)) b25
  have b146 := tm b100 b28
  have b147 := ts b145 b146
  have b148 := tm (tc x y (2)) b147
  have b149 := tm b148 b46
  have b150 := tm b149 b65
  have b151 := ta b144 b150
  have b152 := tm b82 (tc x y (-1))
  have b153 := tq (tc x y (0))
  have b154 := ts b152 b153
  have b155 := tm b154 b79
  have b156 := ta b151 b155
  have b157 := ts b119 b156
  have b158 := tq b157
  have b159 := tm (tc x y (4)) b118
  have b160 := tm b159 b156
  have b161 := ts b158 b160
  rw [← root]
  exact b161
#print axioms projectP20000

end Gate66
