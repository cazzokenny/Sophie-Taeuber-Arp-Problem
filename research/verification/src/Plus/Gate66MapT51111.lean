import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT511110 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-16*(k:Int))*x)*y),
    (((-4*(k:Int))*(x^2))+((24*(w.center:Int))*(y^2))),
    (((((-8*(k:Int)^2)*((x^2)^2))+(((8*(k:Int)^2)*((x^2)*x))*y))+(((-48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((-48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT511111 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-4*(k:Int))*(x^2))+(((8*(k:Int))*x)*y)),
    ((((4*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y))+((-24*(w.center:Int))*(y^2))),
    (((((8*(k:Int)^2)*((x^2)^2))+(((-16*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 8*(k:Int)^2 + 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT511112 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-16*(k:Int))*x)*y),
    (((-8*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((((-8*(k:Int)^2)*((x^2)^2))+(((16*(k:Int)^2 - 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((-96*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT511113 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (1),
    ((0)*(y^2)),
    ((((2*(k:Int))*(x^2))+(((4*(k:Int))*x)*y))+((12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)*x))*y)+(((-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetT51111 (k : Nat) (w : Five) : Packet :=
  let p0 := sqP px
  let p1 := prodP (pc (-4*(k:Int))) p0
  let p2 := prodP (pc (8*(k:Int))) px
  let p3 := prodP p2 py
  let p4 := plus p1 p3
  let p5 := sqP py
  let p6 := prodP (pc (24*(w.center:Int))) p5
  let p7 := plus p1 p6
  let p8 := prodP p4 p7
  let p9 := prodP (pc (4*(k:Int))) p0
  let p10 := prodP (pc (-4*(k:Int))) px
  let p11 := prodP p10 py
  let p12 := plus p9 p11
  let p13 := prodP (pc (-24*(w.center:Int))) p5
  let p14 := plus p12 p13
  let p15 := prodP (pc (-16*(k:Int))) px
  let p16 := prodP p15 py
  let p17 := minus p14 p16
  let p18 := prodP p17 p14
  let p19 := plus p8 p18
  let p20 := prodP (pc (-8*(k:Int))) p0
  let p21 := prodP (pc (-8*(k:Int))) px
  let p22 := prodP p21 py
  let p23 := plus p20 p22
  let p24 := prodP p7 p23
  let p25 := minus p19 p24
  let p26 := sqP p0
  let p27 := prodP (pc (-8*(k:Int)^2)) p26
  let p28 := prodP p0 px
  let p29 := prodP (pc (8*(k:Int)^2)) p28
  let p30 := prodP p29 py
  let p31 := plus p27 p30
  let p32 := prodP (pc (-48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) p0
  let p33 := prodP p32 p5
  let p34 := plus p31 p33
  let p35 := prodP (pc (-48*(w.center:Int)*(k:Int))) px
  let p36 := prodP p5 py
  let p37 := prodP p35 p36
  let p38 := plus p34 p37
  let p39 := prodP (pc (2)) p38
  let p40 := minus p25 p39
  let p41 := prodP p16 p38
  let p42 := minus p23 p4
  let p43 := prodP (pc (8*(k:Int)^2)) p26
  let p44 := prodP (pc (-16*(k:Int)^2)) p28
  let p45 := prodP p44 py
  let p46 := plus p43 p45
  let p47 := prodP (pc (-24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 8*(k:Int)^2 + 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) p0
  let p48 := prodP p47 p5
  let p49 := plus p46 p48
  let p50 := prodP (pc (48*(w.center:Int)*(k:Int))) px
  let p51 := prodP p50 p36
  let p52 := plus p49 p51
  let p53 := prodP p42 p52
  let p54 := plus p41 p53
  let p55 := prodP (pc (16*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) p0
  let p56 := prodP p55 p5
  let p57 := plus p27 p56
  let p58 := prodP (pc (-96*(w.center:Int)*(k:Int))) px
  let p59 := prodP p58 p36
  let p60 := plus p57 p59
  let p61 := prodP p14 p60
  let p62 := minus p54 p61
  let p63 := prodP p40 p62
  let p64 := prodP p4 p38
  let p65 := prodP p17 p52
  let p66 := plus p64 p65
  let p67 := prodP p7 p60
  let p68 := minus p66 p67
  let p69 := prodP p16 p7
  let p70 := prodP p42 p14
  let p71 := plus p69 p70
  let p72 := prodP p14 p23
  let p73 := minus p71 p72
  let p74 := prodP (pc (2)) p52
  let p75 := minus p73 p74
  let p76 := prodP p68 p75
  let p77 := minus p63 p76
  let p78 := sqP p77
  let p79 := prodP (pc (-1)) p78
  let p80 := prodP (pc (0)) p77
  let p81 := prodP p16 p16
  let p82 := prodP p42 p4
  let p83 := plus p81 p82
  let p84 := prodP p14 p16
  let p85 := minus p83 p84
  let p86 := prodP (pc (2)) p60
  let p87 := plus p85 p86
  let p88 := prodP p68 p87
  let p89 := prodP p4 p16
  let p90 := prodP p17 p4
  let p91 := plus p89 p90
  let p92 := prodP p7 p16
  let p93 := minus p91 p92
  let p94 := plus p93 p74
  let p95 := prodP p94 p62
  let p96 := minus p88 p95
  let p97 := prodP p80 p96
  let p98 := plus p79 p97
  let p99 := sqP p96
  let p100 := prodP (pc (1)) p99
  let p101 := plus p98 p100
  let p102 := prodP (pc (0)) p5
  let p103 := prodP p102 p77
  let p104 := prodP (pc (2*(k:Int))) p0
  let p105 := prodP (pc (4*(k:Int))) px
  let p106 := prodP p105 py
  let p107 := plus p104 p106
  let p108 := prodP (pc (12*(w.center:Int))) p5
  let p109 := plus p107 p108
  let p110 := prodP p109 p96
  let p111 := plus p103 p110
  let p112 := prodP (pc (4*(k:Int)^2)) p28
  let p113 := prodP p112 py
  let p114 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)) p0
  let p115 := prodP p114 p5
  let p116 := plus p113 p115
  let p117 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p118 := prodP p117 p36
  let p119 := plus p116 p118
  let p120 := prodP p94 p75
  let p121 := prodP p40 p87
  let p122 := minus p120 p121
  let p123 := prodP p119 p122
  let p124 := plus p111 p123
  let p125 := prodP p124 p122
  let p126 := plus p101 p125
  p126

theorem projectT51111 (k : Nat) (w : Five) :
    Projected k w T5 ⟨true,true,true,true⟩ 20 (packetT51111 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT511110 k w x y).at3 X Y 1*1=(2)*X^2 := by
    simp [eT511110,Line.at3] <;> grind
  have h1 : (eT511111 k w x y).at3 X Y 1*1=(2)*X*Y := by
    simp [eT511111,Line.at3] <;> grind
  have h2 : (eT511112 k w x y).at3 X Y 1*1=(2)*Y^2 := by
    simp [eT511112,Line.at3] <;> grind
  have h3 : (eT511113 k w x y).at3 X Y 1=0 := by
    simp [eT511113,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tq (tx x y)
  have b1 := tm (tc x y (-4*(k:Int))) b0
  have b2 := tm (tc x y (8*(k:Int))) (tx x y)
  have b3 := tm b2 (ty x y)
  have b4 := ta b1 b3
  have b5 := tq (ty x y)
  have b6 := tm (tc x y (24*(w.center:Int))) b5
  have b7 := ta b1 b6
  have b8 := tm b4 b7
  have b9 := tm (tc x y (4*(k:Int))) b0
  have b10 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b11 := tm b10 (ty x y)
  have b12 := ta b9 b11
  have b13 := tm (tc x y (-24*(w.center:Int))) b5
  have b14 := ta b12 b13
  have b15 := tm (tc x y (-16*(k:Int))) (tx x y)
  have b16 := tm b15 (ty x y)
  have b17 := ts b14 b16
  have b18 := tm b17 b14
  have b19 := ta b8 b18
  have b20 := tm (tc x y (-8*(k:Int))) b0
  have b21 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b22 := tm b21 (ty x y)
  have b23 := ta b20 b22
  have b24 := tm b7 b23
  have b25 := ts b19 b24
  have b26 := tq b0
  have b27 := tm (tc x y (-8*(k:Int)^2)) b26
  have b28 := tm b0 (tx x y)
  have b29 := tm (tc x y (8*(k:Int)^2)) b28
  have b30 := tm b29 (ty x y)
  have b31 := ta b27 b30
  have b32 := tm (tc x y (-48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) b0
  have b33 := tm b32 b5
  have b34 := ta b31 b33
  have b35 := tm (tc x y (-48*(w.center:Int)*(k:Int))) (tx x y)
  have b36 := tm b5 (ty x y)
  have b37 := tm b35 b36
  have b38 := ta b34 b37
  have b39 := tm (tc x y (2)) b38
  have b40 := ts b25 b39
  have b41 := tm b16 b38
  have b42 := ts b23 b4
  have b43 := tm (tc x y (8*(k:Int)^2)) b26
  have b44 := tm (tc x y (-16*(k:Int)^2)) b28
  have b45 := tm b44 (ty x y)
  have b46 := ta b43 b45
  have b47 := tm (tc x y (-24*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 8*(k:Int)^2 + 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) b0
  have b48 := tm b47 b5
  have b49 := ta b46 b48
  have b50 := tm (tc x y (48*(w.center:Int)*(k:Int))) (tx x y)
  have b51 := tm b50 b36
  have b52 := ta b49 b51
  have b53 := tm b42 b52
  have b54 := ta b41 b53
  have b55 := tm (tc x y (16*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) b0
  have b56 := tm b55 b5
  have b57 := ta b27 b56
  have b58 := tm (tc x y (-96*(w.center:Int)*(k:Int))) (tx x y)
  have b59 := tm b58 b36
  have b60 := ta b57 b59
  have b61 := tm b14 b60
  have b62 := ts b54 b61
  have b63 := tm b40 b62
  have b64 := tm b4 b38
  have b65 := tm b17 b52
  have b66 := ta b64 b65
  have b67 := tm b7 b60
  have b68 := ts b66 b67
  have b69 := tm b16 b7
  have b70 := tm b42 b14
  have b71 := ta b69 b70
  have b72 := tm b14 b23
  have b73 := ts b71 b72
  have b74 := tm (tc x y (2)) b52
  have b75 := ts b73 b74
  have b76 := tm b68 b75
  have b77 := ts b63 b76
  have b78 := tq b77
  have b79 := tm (tc x y (-1)) b78
  have b80 := tm (tc x y (0)) b77
  have b81 := tm b16 b16
  have b82 := tm b42 b4
  have b83 := ta b81 b82
  have b84 := tm b14 b16
  have b85 := ts b83 b84
  have b86 := tm (tc x y (2)) b60
  have b87 := ta b85 b86
  have b88 := tm b68 b87
  have b89 := tm b4 b16
  have b90 := tm b17 b4
  have b91 := ta b89 b90
  have b92 := tm b7 b16
  have b93 := ts b91 b92
  have b94 := ta b93 b74
  have b95 := tm b94 b62
  have b96 := ts b88 b95
  have b97 := tm b80 b96
  have b98 := ta b79 b97
  have b99 := tq b96
  have b100 := tm (tc x y (1)) b99
  have b101 := ta b98 b100
  have b102 := tm (tc x y (0)) b5
  have b103 := tm b102 b77
  have b104 := tm (tc x y (2*(k:Int))) b0
  have b105 := tm (tc x y (4*(k:Int))) (tx x y)
  have b106 := tm b105 (ty x y)
  have b107 := ta b104 b106
  have b108 := tm (tc x y (12*(w.center:Int))) b5
  have b109 := ta b107 b108
  have b110 := tm b109 b96
  have b111 := ta b103 b110
  have b112 := tm (tc x y (4*(k:Int)^2)) b28
  have b113 := tm b112 (ty x y)
  have b114 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)) b0
  have b115 := tm b114 b5
  have b116 := ta b113 b115
  have b117 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b118 := tm b117 b36
  have b119 := ta b116 b118
  have b120 := tm b94 b75
  have b121 := tm b40 b87
  have b122 := ts b120 b121
  have b123 := tm b119 b122
  have b124 := ta b111 b123
  have b125 := tm b124 b122
  have b126 := ta b101 b125
  rw [← root]
  exact b126
#print axioms projectT51111

end Gate66
