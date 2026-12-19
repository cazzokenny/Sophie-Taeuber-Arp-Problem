import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT200000 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((((4*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y))+((24*(w.center:Int))*(y^2))),
    (((-16*(k:Int))*x)*y),
    ((((((2*(k:Int)^2)*((x^2)^2))+(((-8*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2)*(x^2))*(y^2)))+(((-48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((72*(w.center:Int)^2)*((y^2)^2)))⟩
private def eT200001 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-4*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y)),
    (((8*(k:Int))*x)*y),
    (((-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 32*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2))⟩
private def eT200002 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((8*(k:Int))*(x^2)),
    (((8*(k:Int))*(x^2))+(((-16*(k:Int))*x)*y)),
    ((((8*(k:Int)^2)*((x^2)^2))+(((-16*(k:Int)^2)*((x^2)*x))*y))+(((48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eT200003 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (0),
    ((((-2*(k:Int))*(x^2))+(((4*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((8*(k:Int))*x)*y),
    ((((((-(k:Int)^2)*((x^2)^2))+(((4*(k:Int)^2)*((x^2)*x))*y))+(((-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩

def packetT20000 (k : Nat) (w : Five) : Packet :=
  let p0 := sqP px
  let p1 := prodP (pc (-4*(k:Int))) p0
  let p2 := prodP (pc (-4*(k:Int))) px
  let p3 := prodP p2 py
  let p4 := plus p1 p3
  let p5 := prodP (pc (-16*(k:Int))) px
  let p6 := prodP p5 py
  let p7 := prodP p4 p6
  let p8 := prodP (pc (8*(k:Int))) px
  let p9 := prodP p8 py
  let p10 := prodP (pc (4*(k:Int))) p0
  let p11 := prodP (pc (-8*(k:Int))) px
  let p12 := prodP p11 py
  let p13 := plus p10 p12
  let p14 := sqP py
  let p15 := prodP (pc (24*(w.center:Int))) p14
  let p16 := plus p13 p15
  let p17 := minus p9 p16
  let p18 := prodP p17 p9
  let p19 := plus p7 p18
  let p20 := prodP (pc (8*(k:Int))) p0
  let p21 := plus p20 p6
  let p22 := prodP p6 p21
  let p23 := minus p19 p22
  let p24 := sqP p0
  let p25 := prodP (pc (2*(k:Int)^2)) p24
  let p26 := prodP p0 px
  let p27 := prodP (pc (-8*(k:Int)^2)) p26
  let p28 := prodP p27 py
  let p29 := plus p25 p28
  let p30 := prodP (pc (24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2)) p0
  let p31 := prodP p30 p14
  let p32 := plus p29 p31
  let p33 := prodP (pc (-48*(w.center:Int)*(k:Int))) px
  let p34 := prodP p14 py
  let p35 := prodP p33 p34
  let p36 := plus p32 p35
  let p37 := sqP p14
  let p38 := prodP (pc (72*(w.center:Int)^2)) p37
  let p39 := plus p36 p38
  let p40 := prodP (pc (-2)) p39
  let p41 := minus p23 p40
  let p42 := prodP p20 p39
  let p43 := minus p21 p4
  let p44 := prodP (pc (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 32*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) p0
  let p45 := prodP p44 p14
  let p46 := prodP p43 p45
  let p47 := plus p42 p46
  let p48 := prodP (pc (8*(k:Int)^2)) p24
  let p49 := prodP (pc (-16*(k:Int)^2)) p26
  let p50 := prodP p49 py
  let p51 := plus p48 p50
  let p52 := prodP (pc (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) p0
  let p53 := prodP p52 p14
  let p54 := plus p51 p53
  let p55 := prodP p9 p54
  let p56 := minus p47 p55
  let p57 := prodP p41 p56
  let p58 := prodP p4 p39
  let p59 := prodP p17 p45
  let p60 := plus p58 p59
  let p61 := prodP p6 p54
  let p62 := minus p60 p61
  let p63 := prodP p20 p6
  let p64 := prodP p43 p9
  let p65 := plus p63 p64
  let p66 := prodP p9 p21
  let p67 := minus p65 p66
  let p68 := prodP (pc (-2)) p45
  let p69 := minus p67 p68
  let p70 := prodP p62 p69
  let p71 := minus p57 p70
  let p72 := sqP p71
  let p73 := prodP (pc (-1)) p72
  let p74 := prodP (pc (0)) p71
  let p75 := prodP p20 p16
  let p76 := prodP p43 p4
  let p77 := plus p75 p76
  let p78 := prodP p9 p20
  let p79 := minus p77 p78
  let p80 := prodP (pc (-2)) p54
  let p81 := plus p79 p80
  let p82 := prodP p62 p81
  let p83 := prodP p4 p16
  let p84 := prodP p17 p4
  let p85 := plus p83 p84
  let p86 := prodP p6 p20
  let p87 := minus p85 p86
  let p88 := plus p87 p68
  let p89 := prodP p88 p56
  let p90 := minus p82 p89
  let p91 := prodP p74 p90
  let p92 := plus p73 p91
  let p93 := sqP p90
  let p94 := prodP (pc (0)) p93
  let p95 := plus p92 p94
  let p96 := prodP (pc (-2*(k:Int))) p0
  let p97 := prodP (pc (4*(k:Int))) px
  let p98 := prodP p97 py
  let p99 := plus p96 p98
  let p100 := prodP (pc (-12*(w.center:Int))) p14
  let p101 := plus p99 p100
  let p102 := prodP p101 p71
  let p103 := prodP p9 p90
  let p104 := plus p102 p103
  let p105 := prodP (pc (-(k:Int)^2)) p24
  let p106 := prodP (pc (4*(k:Int)^2)) p26
  let p107 := prodP p106 py
  let p108 := plus p105 p107
  let p109 := prodP (pc (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p0
  let p110 := prodP p109 p14
  let p111 := plus p108 p110
  let p112 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p113 := prodP p112 p34
  let p114 := plus p111 p113
  let p115 := prodP (pc (-36*(w.center:Int)^2)) p37
  let p116 := plus p114 p115
  let p117 := prodP p88 p69
  let p118 := prodP p41 p81
  let p119 := minus p117 p118
  let p120 := prodP p116 p119
  let p121 := plus p104 p120
  let p122 := prodP p121 p119
  let p123 := plus p95 p122
  p123

theorem projectT20000 (k : Nat) (w : Five) :
    Projected k w T2 ⟨false,false,false,false⟩ 20 (packetT20000 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT200000 k w x y).at3 X Y 1*1=(-2)*X^2 := by
    simp [eT200000,Line.at3] <;> grind
  have h1 : (eT200001 k w x y).at3 X Y 1*1=(-2)*X*Y := by
    simp [eT200001,Line.at3] <;> grind
  have h2 : (eT200002 k w x y).at3 X Y 1*1=(-2)*Y^2 := by
    simp [eT200002,Line.at3] <;> grind
  have h3 : (eT200003 k w x y).at3 X Y 1=0 := by
    simp [eT200003,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tq (tx x y)
  have b1 := tm (tc x y (-4*(k:Int))) b0
  have b2 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b3 := tm b2 (ty x y)
  have b4 := ta b1 b3
  have b5 := tm (tc x y (-16*(k:Int))) (tx x y)
  have b6 := tm b5 (ty x y)
  have b7 := tm b4 b6
  have b8 := tm (tc x y (8*(k:Int))) (tx x y)
  have b9 := tm b8 (ty x y)
  have b10 := tm (tc x y (4*(k:Int))) b0
  have b11 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b12 := tm b11 (ty x y)
  have b13 := ta b10 b12
  have b14 := tq (ty x y)
  have b15 := tm (tc x y (24*(w.center:Int))) b14
  have b16 := ta b13 b15
  have b17 := ts b9 b16
  have b18 := tm b17 b9
  have b19 := ta b7 b18
  have b20 := tm (tc x y (8*(k:Int))) b0
  have b21 := ta b20 b6
  have b22 := tm b6 b21
  have b23 := ts b19 b22
  have b24 := tq b0
  have b25 := tm (tc x y (2*(k:Int)^2)) b24
  have b26 := tm b0 (tx x y)
  have b27 := tm (tc x y (-8*(k:Int)^2)) b26
  have b28 := tm b27 (ty x y)
  have b29 := ta b25 b28
  have b30 := tm (tc x y (24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2)) b0
  have b31 := tm b30 b14
  have b32 := ta b29 b31
  have b33 := tm (tc x y (-48*(w.center:Int)*(k:Int))) (tx x y)
  have b34 := tm b14 (ty x y)
  have b35 := tm b33 b34
  have b36 := ta b32 b35
  have b37 := tq b14
  have b38 := tm (tc x y (72*(w.center:Int)^2)) b37
  have b39 := ta b36 b38
  have b40 := tm (tc x y (-2)) b39
  have b41 := ts b23 b40
  have b42 := tm b20 b39
  have b43 := ts b21 b4
  have b44 := tm (tc x y (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 32*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) b0
  have b45 := tm b44 b14
  have b46 := tm b43 b45
  have b47 := ta b42 b46
  have b48 := tm (tc x y (8*(k:Int)^2)) b24
  have b49 := tm (tc x y (-16*(k:Int)^2)) b26
  have b50 := tm b49 (ty x y)
  have b51 := ta b48 b50
  have b52 := tm (tc x y (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) b0
  have b53 := tm b52 b14
  have b54 := ta b51 b53
  have b55 := tm b9 b54
  have b56 := ts b47 b55
  have b57 := tm b41 b56
  have b58 := tm b4 b39
  have b59 := tm b17 b45
  have b60 := ta b58 b59
  have b61 := tm b6 b54
  have b62 := ts b60 b61
  have b63 := tm b20 b6
  have b64 := tm b43 b9
  have b65 := ta b63 b64
  have b66 := tm b9 b21
  have b67 := ts b65 b66
  have b68 := tm (tc x y (-2)) b45
  have b69 := ts b67 b68
  have b70 := tm b62 b69
  have b71 := ts b57 b70
  have b72 := tq b71
  have b73 := tm (tc x y (-1)) b72
  have b74 := tm (tc x y (0)) b71
  have b75 := tm b20 b16
  have b76 := tm b43 b4
  have b77 := ta b75 b76
  have b78 := tm b9 b20
  have b79 := ts b77 b78
  have b80 := tm (tc x y (-2)) b54
  have b81 := ta b79 b80
  have b82 := tm b62 b81
  have b83 := tm b4 b16
  have b84 := tm b17 b4
  have b85 := ta b83 b84
  have b86 := tm b6 b20
  have b87 := ts b85 b86
  have b88 := ta b87 b68
  have b89 := tm b88 b56
  have b90 := ts b82 b89
  have b91 := tm b74 b90
  have b92 := ta b73 b91
  have b93 := tq b90
  have b94 := tm (tc x y (0)) b93
  have b95 := ta b92 b94
  have b96 := tm (tc x y (-2*(k:Int))) b0
  have b97 := tm (tc x y (4*(k:Int))) (tx x y)
  have b98 := tm b97 (ty x y)
  have b99 := ta b96 b98
  have b100 := tm (tc x y (-12*(w.center:Int))) b14
  have b101 := ta b99 b100
  have b102 := tm b101 b71
  have b103 := tm b9 b90
  have b104 := ta b102 b103
  have b105 := tm (tc x y (-(k:Int)^2)) b24
  have b106 := tm (tc x y (4*(k:Int)^2)) b26
  have b107 := tm b106 (ty x y)
  have b108 := ta b105 b107
  have b109 := tm (tc x y (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b0
  have b110 := tm b109 b14
  have b111 := ta b108 b110
  have b112 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b113 := tm b112 b34
  have b114 := ta b111 b113
  have b115 := tm (tc x y (-36*(w.center:Int)^2)) b37
  have b116 := ta b114 b115
  have b117 := tm b88 b69
  have b118 := tm b41 b81
  have b119 := ts b117 b118
  have b120 := tm b116 b119
  have b121 := ta b104 b120
  have b122 := tm b121 b119
  have b123 := ta b95 b122
  rw [← root]
  exact b123
#print axioms projectT20000

end Gate66
