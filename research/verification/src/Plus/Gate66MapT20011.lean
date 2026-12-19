import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT200110 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-8*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((0)*(y^2)),
    ((((-16*(k:Int)^2)*((x^2)*x))*y)+(((-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 40*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))*(x^2))*(y^2)))⟩
private def eT200111 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((4*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y)),
    ((((2*(k:Int))*(x^2))+(((-16*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)^2))+(((-12*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 20*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((-24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT200112 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((-8*(k:Int))*(x^2)),
    (((-8*(k:Int))*(x^2))+(((16*(k:Int))*x)*y)),
    ((((-8*(k:Int)^2)*((x^2)^2))+(((16*(k:Int)^2)*((x^2)*x))*y))+(((-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eT200113 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (2),
    (1),
    (((4*(k:Int))*x)*y),
    ((((2*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)*x))*y)+(((-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetT20011 (k : Nat) (w : Five) : Packet :=
  let p0 := sqP px
  let p1 := prodP (pc (4*(k:Int))) p0
  let p2 := prodP (pc (-4*(k:Int))) px
  let p3 := prodP p2 py
  let p4 := plus p1 p3
  let p5 := sqP py
  let p6 := prodP (pc (0)) p5
  let p7 := prodP p4 p6
  let p8 := prodP (pc (2*(k:Int))) p0
  let p9 := prodP (pc (-16*(k:Int))) px
  let p10 := prodP p9 py
  let p11 := plus p8 p10
  let p12 := prodP (pc (-12*(w.center:Int))) p5
  let p13 := plus p11 p12
  let p14 := prodP (pc (-8*(k:Int))) p0
  let p15 := prodP (pc (-8*(k:Int))) px
  let p16 := prodP p15 py
  let p17 := plus p14 p16
  let p18 := minus p13 p17
  let p19 := prodP p18 p13
  let p20 := plus p7 p19
  let p21 := prodP (pc (16*(k:Int))) px
  let p22 := prodP p21 py
  let p23 := plus p14 p22
  let p24 := prodP p6 p23
  let p25 := minus p20 p24
  let p26 := prodP p0 px
  let p27 := prodP (pc (-16*(k:Int)^2)) p26
  let p28 := prodP p27 py
  let p29 := prodP (pc (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 40*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))) p0
  let p30 := prodP p29 p5
  let p31 := plus p28 p30
  let p32 := prodP (pc (2)) p31
  let p33 := minus p25 p32
  let p34 := prodP p14 p31
  let p35 := minus p23 p4
  let p36 := sqP p0
  let p37 := prodP (pc (4*(k:Int)^2)) p36
  let p38 := prodP (pc (-12*(k:Int)^2)) p26
  let p39 := prodP p38 py
  let p40 := plus p37 p39
  let p41 := prodP (pc (24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 20*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p0
  let p42 := prodP p41 p5
  let p43 := plus p40 p42
  let p44 := prodP (pc (-24*(w.center:Int)*(k:Int))) px
  let p45 := prodP p5 py
  let p46 := prodP p44 p45
  let p47 := plus p43 p46
  let p48 := prodP p35 p47
  let p49 := plus p34 p48
  let p50 := prodP (pc (-8*(k:Int)^2)) p36
  let p51 := prodP (pc (16*(k:Int)^2)) p26
  let p52 := prodP p51 py
  let p53 := plus p50 p52
  let p54 := prodP (pc (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) p0
  let p55 := prodP p54 p5
  let p56 := plus p53 p55
  let p57 := prodP p13 p56
  let p58 := minus p49 p57
  let p59 := prodP p33 p58
  let p60 := prodP p4 p31
  let p61 := prodP p18 p47
  let p62 := plus p60 p61
  let p63 := prodP p6 p56
  let p64 := minus p62 p63
  let p65 := prodP p14 p6
  let p66 := prodP p35 p13
  let p67 := plus p65 p66
  let p68 := prodP p13 p23
  let p69 := minus p67 p68
  let p70 := prodP (pc (2)) p47
  let p71 := minus p69 p70
  let p72 := prodP p64 p71
  let p73 := minus p59 p72
  let p74 := sqP p73
  let p75 := prodP (pc (0)) p74
  let p76 := prodP (pc (2)) p73
  let p77 := prodP p14 p17
  let p78 := prodP p35 p4
  let p79 := plus p77 p78
  let p80 := prodP p13 p14
  let p81 := minus p79 p80
  let p82 := prodP (pc (2)) p56
  let p83 := plus p81 p82
  let p84 := prodP p64 p83
  let p85 := prodP p4 p17
  let p86 := prodP p18 p4
  let p87 := plus p85 p86
  let p88 := prodP p6 p14
  let p89 := minus p87 p88
  let p90 := plus p89 p70
  let p91 := prodP p90 p58
  let p92 := minus p84 p91
  let p93 := prodP p76 p92
  let p94 := plus p75 p93
  let p95 := sqP p92
  let p96 := prodP (pc (1)) p95
  let p97 := plus p94 p96
  let p98 := prodP (pc (4*(k:Int))) px
  let p99 := prodP p98 py
  let p100 := prodP p99 p73
  let p101 := prodP (pc (8*(k:Int))) px
  let p102 := prodP p101 py
  let p103 := plus p8 p102
  let p104 := prodP (pc (12*(w.center:Int))) p5
  let p105 := plus p103 p104
  let p106 := prodP p105 p92
  let p107 := plus p100 p106
  let p108 := prodP (pc (4*(k:Int)^2)) p26
  let p109 := prodP p108 py
  let p110 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p0
  let p111 := prodP p110 p5
  let p112 := plus p109 p111
  let p113 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p114 := prodP p113 p45
  let p115 := plus p112 p114
  let p116 := prodP p90 p71
  let p117 := prodP p33 p83
  let p118 := minus p116 p117
  let p119 := prodP p115 p118
  let p120 := plus p107 p119
  let p121 := prodP p120 p118
  let p122 := plus p97 p121
  p122

theorem projectT20011 (k : Nat) (w : Five) :
    Projected k w T2 ⟨false,false,true,true⟩ 20 (packetT20011 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT200110 k w x y).at3 X Y 1*1=(2)*X^2 := by
    simp [eT200110,Line.at3] <;> grind
  have h1 : (eT200111 k w x y).at3 X Y 1*1=(2)*X*Y := by
    simp [eT200111,Line.at3] <;> grind
  have h2 : (eT200112 k w x y).at3 X Y 1*1=(2)*Y^2 := by
    simp [eT200112,Line.at3] <;> grind
  have h3 : (eT200113 k w x y).at3 X Y 1=0 := by
    simp [eT200113,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tq (tx x y)
  have b1 := tm (tc x y (4*(k:Int))) b0
  have b2 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b3 := tm b2 (ty x y)
  have b4 := ta b1 b3
  have b5 := tq (ty x y)
  have b6 := tm (tc x y (0)) b5
  have b7 := tm b4 b6
  have b8 := tm (tc x y (2*(k:Int))) b0
  have b9 := tm (tc x y (-16*(k:Int))) (tx x y)
  have b10 := tm b9 (ty x y)
  have b11 := ta b8 b10
  have b12 := tm (tc x y (-12*(w.center:Int))) b5
  have b13 := ta b11 b12
  have b14 := tm (tc x y (-8*(k:Int))) b0
  have b15 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b16 := tm b15 (ty x y)
  have b17 := ta b14 b16
  have b18 := ts b13 b17
  have b19 := tm b18 b13
  have b20 := ta b7 b19
  have b21 := tm (tc x y (16*(k:Int))) (tx x y)
  have b22 := tm b21 (ty x y)
  have b23 := ta b14 b22
  have b24 := tm b6 b23
  have b25 := ts b20 b24
  have b26 := tm b0 (tx x y)
  have b27 := tm (tc x y (-16*(k:Int)^2)) b26
  have b28 := tm b27 (ty x y)
  have b29 := tm (tc x y (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 40*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))) b0
  have b30 := tm b29 b5
  have b31 := ta b28 b30
  have b32 := tm (tc x y (2)) b31
  have b33 := ts b25 b32
  have b34 := tm b14 b31
  have b35 := ts b23 b4
  have b36 := tq b0
  have b37 := tm (tc x y (4*(k:Int)^2)) b36
  have b38 := tm (tc x y (-12*(k:Int)^2)) b26
  have b39 := tm b38 (ty x y)
  have b40 := ta b37 b39
  have b41 := tm (tc x y (24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 20*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b0
  have b42 := tm b41 b5
  have b43 := ta b40 b42
  have b44 := tm (tc x y (-24*(w.center:Int)*(k:Int))) (tx x y)
  have b45 := tm b5 (ty x y)
  have b46 := tm b44 b45
  have b47 := ta b43 b46
  have b48 := tm b35 b47
  have b49 := ta b34 b48
  have b50 := tm (tc x y (-8*(k:Int)^2)) b36
  have b51 := tm (tc x y (16*(k:Int)^2)) b26
  have b52 := tm b51 (ty x y)
  have b53 := ta b50 b52
  have b54 := tm (tc x y (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) b0
  have b55 := tm b54 b5
  have b56 := ta b53 b55
  have b57 := tm b13 b56
  have b58 := ts b49 b57
  have b59 := tm b33 b58
  have b60 := tm b4 b31
  have b61 := tm b18 b47
  have b62 := ta b60 b61
  have b63 := tm b6 b56
  have b64 := ts b62 b63
  have b65 := tm b14 b6
  have b66 := tm b35 b13
  have b67 := ta b65 b66
  have b68 := tm b13 b23
  have b69 := ts b67 b68
  have b70 := tm (tc x y (2)) b47
  have b71 := ts b69 b70
  have b72 := tm b64 b71
  have b73 := ts b59 b72
  have b74 := tq b73
  have b75 := tm (tc x y (0)) b74
  have b76 := tm (tc x y (2)) b73
  have b77 := tm b14 b17
  have b78 := tm b35 b4
  have b79 := ta b77 b78
  have b80 := tm b13 b14
  have b81 := ts b79 b80
  have b82 := tm (tc x y (2)) b56
  have b83 := ta b81 b82
  have b84 := tm b64 b83
  have b85 := tm b4 b17
  have b86 := tm b18 b4
  have b87 := ta b85 b86
  have b88 := tm b6 b14
  have b89 := ts b87 b88
  have b90 := ta b89 b70
  have b91 := tm b90 b58
  have b92 := ts b84 b91
  have b93 := tm b76 b92
  have b94 := ta b75 b93
  have b95 := tq b92
  have b96 := tm (tc x y (1)) b95
  have b97 := ta b94 b96
  have b98 := tm (tc x y (4*(k:Int))) (tx x y)
  have b99 := tm b98 (ty x y)
  have b100 := tm b99 b73
  have b101 := tm (tc x y (8*(k:Int))) (tx x y)
  have b102 := tm b101 (ty x y)
  have b103 := ta b8 b102
  have b104 := tm (tc x y (12*(w.center:Int))) b5
  have b105 := ta b103 b104
  have b106 := tm b105 b92
  have b107 := ta b100 b106
  have b108 := tm (tc x y (4*(k:Int)^2)) b26
  have b109 := tm b108 (ty x y)
  have b110 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b0
  have b111 := tm b110 b5
  have b112 := ta b109 b111
  have b113 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b114 := tm b113 b45
  have b115 := ta b112 b114
  have b116 := tm b90 b71
  have b117 := tm b33 b83
  have b118 := ts b116 b117
  have b119 := tm b115 b118
  have b120 := ta b107 b119
  have b121 := tm b120 b118
  have b122 := ta b97 b121
  rw [← root]
  exact b122
#print axioms projectT20011

end Gate66
