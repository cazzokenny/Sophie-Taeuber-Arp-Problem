import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT311000 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((4*(k:Int))*(x^2))+((-24*(w.center:Int))*(y^2))),
    (((4*(k:Int))*(x^2))+((-24*(w.center:Int))*(y^2))),
    ((((((6*(k:Int)^2)*((x^2)^2))+(((-8*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.center:Int)*(k:Int) - 48*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-72*(w.center:Int)^2)*((y^2)^2)))⟩
private def eT311001 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-4*(k:Int))*(x^2))+(((8*(k:Int))*x)*y)),
    ((((-2*(k:Int))*(x^2))+(((4*(k:Int))*x)*y))+((12*(w.center:Int))*(y^2))),
    ((((-4*(k:Int)^2)*((x^2)^2))+(((8*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) - 8*(k:Int)^2 + 24*(k:Int)*(w.right:Int) + 48*(k:Int)*(w.top:Int))*(x^2))*(y^2)))⟩
private def eT311002 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((8*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((((4*(k:Int))*(x^2))+(((-16*(k:Int))*x)*y))+((-24*(w.center:Int))*(y^2))),
    ((((8*(k:Int)^2)*((x^2)^2))+(((-16*(k:Int)^2)*((x^2)*x))*y))+(((48*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 - 48*(k:Int)*(w.top:Int))*(x^2))*(y^2)))⟩
private def eT311003 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (1),
    ((((-2*(k:Int))*(x^2))+(((4*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((8*(k:Int))*x)*y),
    ((((((-(k:Int)^2)*((x^2)^2))+(((4*(k:Int)^2)*((x^2)*x))*y))+(((-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩

def packetT31100 (k : Nat) (w : Five) : Packet :=
  let p0 := sqP px
  let p1 := prodP (pc (-4*(k:Int))) p0
  let p2 := prodP (pc (8*(k:Int))) px
  let p3 := prodP p2 py
  let p4 := plus p1 p3
  let p5 := prodP (pc (4*(k:Int))) p0
  let p6 := sqP py
  let p7 := prodP (pc (-24*(w.center:Int))) p6
  let p8 := plus p5 p7
  let p9 := prodP p4 p8
  let p10 := prodP (pc (-2*(k:Int))) p0
  let p11 := prodP (pc (4*(k:Int))) px
  let p12 := prodP p11 py
  let p13 := plus p10 p12
  let p14 := prodP (pc (12*(w.center:Int))) p6
  let p15 := plus p13 p14
  let p16 := minus p15 p8
  let p17 := prodP p16 p15
  let p18 := plus p9 p17
  let p19 := prodP (pc (-16*(k:Int))) px
  let p20 := prodP p19 py
  let p21 := plus p5 p20
  let p22 := plus p21 p7
  let p23 := prodP p8 p22
  let p24 := minus p18 p23
  let p25 := sqP p0
  let p26 := prodP (pc (6*(k:Int)^2)) p25
  let p27 := prodP p0 px
  let p28 := prodP (pc (-8*(k:Int)^2)) p27
  let p29 := prodP p28 py
  let p30 := plus p26 p29
  let p31 := prodP (pc (-24*(w.center:Int)*(k:Int) - 48*(k:Int)*(w.top:Int))) p0
  let p32 := prodP p31 p6
  let p33 := plus p30 p32
  let p34 := prodP (pc (48*(w.center:Int)*(k:Int))) px
  let p35 := prodP p6 py
  let p36 := prodP p34 p35
  let p37 := plus p33 p36
  let p38 := sqP p6
  let p39 := prodP (pc (-72*(w.center:Int)^2)) p38
  let p40 := plus p37 p39
  let p41 := prodP (pc (2)) p40
  let p42 := minus p24 p41
  let p43 := prodP (pc (8*(k:Int))) p0
  let p44 := prodP (pc (-8*(k:Int))) px
  let p45 := prodP p44 py
  let p46 := plus p43 p45
  let p47 := prodP p46 p40
  let p48 := minus p22 p4
  let p49 := prodP (pc (-4*(k:Int)^2)) p25
  let p50 := prodP (pc (8*(k:Int)^2)) p27
  let p51 := prodP p50 py
  let p52 := plus p49 p51
  let p53 := prodP (pc (24*(w.center:Int)*(k:Int) - 8*(k:Int)^2 + 24*(k:Int)*(w.right:Int) + 48*(k:Int)*(w.top:Int))) p0
  let p54 := prodP p53 p6
  let p55 := plus p52 p54
  let p56 := prodP p48 p55
  let p57 := plus p47 p56
  let p58 := prodP (pc (8*(k:Int)^2)) p25
  let p59 := prodP (pc (-16*(k:Int)^2)) p27
  let p60 := prodP p59 py
  let p61 := plus p58 p60
  let p62 := prodP (pc (48*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 - 48*(k:Int)*(w.top:Int))) p0
  let p63 := prodP p62 p6
  let p64 := plus p61 p63
  let p65 := prodP p15 p64
  let p66 := minus p57 p65
  let p67 := prodP p42 p66
  let p68 := prodP p4 p40
  let p69 := prodP p16 p55
  let p70 := plus p68 p69
  let p71 := prodP p8 p64
  let p72 := minus p70 p71
  let p73 := prodP p46 p8
  let p74 := prodP p48 p15
  let p75 := plus p73 p74
  let p76 := prodP p15 p22
  let p77 := minus p75 p76
  let p78 := prodP (pc (2)) p55
  let p79 := minus p77 p78
  let p80 := prodP p72 p79
  let p81 := minus p67 p80
  let p82 := sqP p81
  let p83 := prodP (pc (-1)) p82
  let p84 := prodP (pc (0)) p81
  let p85 := prodP p48 p4
  let p86 := plus p73 p85
  let p87 := prodP p15 p46
  let p88 := minus p86 p87
  let p89 := prodP (pc (2)) p64
  let p90 := plus p88 p89
  let p91 := prodP p72 p90
  let p92 := prodP p16 p4
  let p93 := plus p9 p92
  let p94 := prodP p8 p46
  let p95 := minus p93 p94
  let p96 := plus p95 p78
  let p97 := prodP p96 p66
  let p98 := minus p91 p97
  let p99 := prodP p84 p98
  let p100 := plus p83 p99
  let p101 := sqP p98
  let p102 := prodP (pc (1)) p101
  let p103 := plus p100 p102
  let p104 := prodP (pc (-12*(w.center:Int))) p6
  let p105 := plus p13 p104
  let p106 := prodP p105 p81
  let p107 := prodP p3 p98
  let p108 := plus p106 p107
  let p109 := prodP (pc (-(k:Int)^2)) p25
  let p110 := prodP (pc (4*(k:Int)^2)) p27
  let p111 := prodP p110 py
  let p112 := plus p109 p111
  let p113 := prodP (pc (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p0
  let p114 := prodP p113 p6
  let p115 := plus p112 p114
  let p116 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p117 := prodP p116 p35
  let p118 := plus p115 p117
  let p119 := prodP (pc (-36*(w.center:Int)^2)) p38
  let p120 := plus p118 p119
  let p121 := prodP p96 p79
  let p122 := prodP p42 p90
  let p123 := minus p121 p122
  let p124 := prodP p120 p123
  let p125 := plus p108 p124
  let p126 := prodP p125 p123
  let p127 := plus p103 p126
  p127

theorem projectT31100 (k : Nat) (w : Five) :
    Projected k w T3 ⟨true,true,false,false⟩ 20 (packetT31100 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT311000 k w x y).at3 X Y 1*1=(2)*X^2 := by
    simp [eT311000,Line.at3] <;> grind
  have h1 : (eT311001 k w x y).at3 X Y 1*1=(2)*X*Y := by
    simp [eT311001,Line.at3] <;> grind
  have h2 : (eT311002 k w x y).at3 X Y 1*1=(2)*Y^2 := by
    simp [eT311002,Line.at3] <;> grind
  have h3 : (eT311003 k w x y).at3 X Y 1=0 := by
    simp [eT311003,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tq (tx x y)
  have b1 := tm (tc x y (-4*(k:Int))) b0
  have b2 := tm (tc x y (8*(k:Int))) (tx x y)
  have b3 := tm b2 (ty x y)
  have b4 := ta b1 b3
  have b5 := tm (tc x y (4*(k:Int))) b0
  have b6 := tq (ty x y)
  have b7 := tm (tc x y (-24*(w.center:Int))) b6
  have b8 := ta b5 b7
  have b9 := tm b4 b8
  have b10 := tm (tc x y (-2*(k:Int))) b0
  have b11 := tm (tc x y (4*(k:Int))) (tx x y)
  have b12 := tm b11 (ty x y)
  have b13 := ta b10 b12
  have b14 := tm (tc x y (12*(w.center:Int))) b6
  have b15 := ta b13 b14
  have b16 := ts b15 b8
  have b17 := tm b16 b15
  have b18 := ta b9 b17
  have b19 := tm (tc x y (-16*(k:Int))) (tx x y)
  have b20 := tm b19 (ty x y)
  have b21 := ta b5 b20
  have b22 := ta b21 b7
  have b23 := tm b8 b22
  have b24 := ts b18 b23
  have b25 := tq b0
  have b26 := tm (tc x y (6*(k:Int)^2)) b25
  have b27 := tm b0 (tx x y)
  have b28 := tm (tc x y (-8*(k:Int)^2)) b27
  have b29 := tm b28 (ty x y)
  have b30 := ta b26 b29
  have b31 := tm (tc x y (-24*(w.center:Int)*(k:Int) - 48*(k:Int)*(w.top:Int))) b0
  have b32 := tm b31 b6
  have b33 := ta b30 b32
  have b34 := tm (tc x y (48*(w.center:Int)*(k:Int))) (tx x y)
  have b35 := tm b6 (ty x y)
  have b36 := tm b34 b35
  have b37 := ta b33 b36
  have b38 := tq b6
  have b39 := tm (tc x y (-72*(w.center:Int)^2)) b38
  have b40 := ta b37 b39
  have b41 := tm (tc x y (2)) b40
  have b42 := ts b24 b41
  have b43 := tm (tc x y (8*(k:Int))) b0
  have b44 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b45 := tm b44 (ty x y)
  have b46 := ta b43 b45
  have b47 := tm b46 b40
  have b48 := ts b22 b4
  have b49 := tm (tc x y (-4*(k:Int)^2)) b25
  have b50 := tm (tc x y (8*(k:Int)^2)) b27
  have b51 := tm b50 (ty x y)
  have b52 := ta b49 b51
  have b53 := tm (tc x y (24*(w.center:Int)*(k:Int) - 8*(k:Int)^2 + 24*(k:Int)*(w.right:Int) + 48*(k:Int)*(w.top:Int))) b0
  have b54 := tm b53 b6
  have b55 := ta b52 b54
  have b56 := tm b48 b55
  have b57 := ta b47 b56
  have b58 := tm (tc x y (8*(k:Int)^2)) b25
  have b59 := tm (tc x y (-16*(k:Int)^2)) b27
  have b60 := tm b59 (ty x y)
  have b61 := ta b58 b60
  have b62 := tm (tc x y (48*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 - 48*(k:Int)*(w.top:Int))) b0
  have b63 := tm b62 b6
  have b64 := ta b61 b63
  have b65 := tm b15 b64
  have b66 := ts b57 b65
  have b67 := tm b42 b66
  have b68 := tm b4 b40
  have b69 := tm b16 b55
  have b70 := ta b68 b69
  have b71 := tm b8 b64
  have b72 := ts b70 b71
  have b73 := tm b46 b8
  have b74 := tm b48 b15
  have b75 := ta b73 b74
  have b76 := tm b15 b22
  have b77 := ts b75 b76
  have b78 := tm (tc x y (2)) b55
  have b79 := ts b77 b78
  have b80 := tm b72 b79
  have b81 := ts b67 b80
  have b82 := tq b81
  have b83 := tm (tc x y (-1)) b82
  have b84 := tm (tc x y (0)) b81
  have b85 := tm b48 b4
  have b86 := ta b73 b85
  have b87 := tm b15 b46
  have b88 := ts b86 b87
  have b89 := tm (tc x y (2)) b64
  have b90 := ta b88 b89
  have b91 := tm b72 b90
  have b92 := tm b16 b4
  have b93 := ta b9 b92
  have b94 := tm b8 b46
  have b95 := ts b93 b94
  have b96 := ta b95 b78
  have b97 := tm b96 b66
  have b98 := ts b91 b97
  have b99 := tm b84 b98
  have b100 := ta b83 b99
  have b101 := tq b98
  have b102 := tm (tc x y (1)) b101
  have b103 := ta b100 b102
  have b104 := tm (tc x y (-12*(w.center:Int))) b6
  have b105 := ta b13 b104
  have b106 := tm b105 b81
  have b107 := tm b3 b98
  have b108 := ta b106 b107
  have b109 := tm (tc x y (-(k:Int)^2)) b25
  have b110 := tm (tc x y (4*(k:Int)^2)) b27
  have b111 := tm b110 (ty x y)
  have b112 := ta b109 b111
  have b113 := tm (tc x y (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b0
  have b114 := tm b113 b6
  have b115 := ta b112 b114
  have b116 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b117 := tm b116 b35
  have b118 := ta b115 b117
  have b119 := tm (tc x y (-36*(w.center:Int)^2)) b38
  have b120 := ta b118 b119
  have b121 := tm b96 b79
  have b122 := tm b42 b90
  have b123 := ts b121 b122
  have b124 := tm b120 b123
  have b125 := ta b108 b124
  have b126 := tm b125 b123
  have b127 := ta b103 b126
  rw [← root]
  exact b127
#print axioms projectT31100

end Gate66
