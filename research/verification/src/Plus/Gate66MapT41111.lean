import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT411110 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-8*(k:Int))*(x^2))+(((-24*(k:Int))*x)*y)),
    (((-8*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    (((((-8*(k:Int)^2)*((x^2)^2))+(((-16*(k:Int)^2)*((x^2)*x))*y))+(((-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 56*(k:Int)^2 - 96*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((-96*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT411111 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((12*(k:Int))*x)*y),
    (((6*(k:Int))*(x^2))+((-12*(w.center:Int))*(y^2))),
    (((((8*(k:Int)^2)*((x^2)^2))+(((-4*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((72*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT411112 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-16*(k:Int))*x)*y),
    (((-8*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((((-8*(k:Int)^2)*((x^2)^2))+(((16*(k:Int)^2 - 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((-96*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT411113 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (2),
    (2),
    (((4*(k:Int))*x)*y),
    ((((2*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)*x))*y)+(((-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetT41111 (k : Nat) (w : Five) : Packet :=
  let p0 := prodP (pc (12*(k:Int))) px
  let p1 := prodP p0 py
  let p2 := sqP px
  let p3 := prodP (pc (-8*(k:Int))) p2
  let p4 := prodP (pc (-8*(k:Int))) px
  let p5 := prodP p4 py
  let p6 := plus p3 p5
  let p7 := prodP p1 p6
  let p8 := prodP (pc (6*(k:Int))) p2
  let p9 := sqP py
  let p10 := prodP (pc (-12*(w.center:Int))) p9
  let p11 := plus p8 p10
  let p12 := prodP (pc (-24*(k:Int))) px
  let p13 := prodP p12 py
  let p14 := plus p3 p13
  let p15 := minus p11 p14
  let p16 := prodP p15 p11
  let p17 := plus p7 p16
  let p18 := prodP p6 p6
  let p19 := minus p17 p18
  let p20 := sqP p2
  let p21 := prodP (pc (-8*(k:Int)^2)) p20
  let p22 := prodP p2 px
  let p23 := prodP (pc (-16*(k:Int)^2)) p22
  let p24 := prodP p23 py
  let p25 := plus p21 p24
  let p26 := prodP (pc (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 56*(k:Int)^2 - 96*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))) p2
  let p27 := prodP p26 p9
  let p28 := plus p25 p27
  let p29 := prodP (pc (-96*(w.center:Int)*(k:Int))) px
  let p30 := prodP p9 py
  let p31 := prodP p29 p30
  let p32 := plus p28 p31
  let p33 := prodP (pc (2)) p32
  let p34 := minus p19 p33
  let p35 := prodP (pc (-16*(k:Int))) px
  let p36 := prodP p35 py
  let p37 := prodP p36 p32
  let p38 := minus p6 p1
  let p39 := prodP (pc (8*(k:Int)^2)) p20
  let p40 := prodP (pc (-4*(k:Int)^2)) p22
  let p41 := prodP p40 py
  let p42 := plus p39 p41
  let p43 := prodP (pc (24*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) p2
  let p44 := prodP p43 p9
  let p45 := plus p42 p44
  let p46 := prodP (pc (72*(w.center:Int)*(k:Int))) px
  let p47 := prodP p46 p30
  let p48 := plus p45 p47
  let p49 := prodP p38 p48
  let p50 := plus p37 p49
  let p51 := prodP (pc (16*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) p2
  let p52 := prodP p51 p9
  let p53 := plus p21 p52
  let p54 := plus p53 p31
  let p55 := prodP p11 p54
  let p56 := minus p50 p55
  let p57 := prodP p34 p56
  let p58 := prodP p1 p32
  let p59 := prodP p15 p48
  let p60 := plus p58 p59
  let p61 := prodP p6 p54
  let p62 := minus p60 p61
  let p63 := prodP p36 p6
  let p64 := prodP p38 p11
  let p65 := plus p63 p64
  let p66 := prodP p11 p6
  let p67 := minus p65 p66
  let p68 := prodP (pc (2)) p48
  let p69 := minus p67 p68
  let p70 := prodP p62 p69
  let p71 := minus p57 p70
  let p72 := sqP p71
  let p73 := prodP (pc (0)) p72
  let p74 := prodP (pc (2)) p71
  let p75 := prodP p36 p14
  let p76 := prodP p38 p1
  let p77 := plus p75 p76
  let p78 := prodP p11 p36
  let p79 := minus p77 p78
  let p80 := prodP (pc (2)) p54
  let p81 := plus p79 p80
  let p82 := prodP p62 p81
  let p83 := prodP p1 p14
  let p84 := prodP p15 p1
  let p85 := plus p83 p84
  let p86 := prodP p6 p36
  let p87 := minus p85 p86
  let p88 := plus p87 p68
  let p89 := prodP p88 p56
  let p90 := minus p82 p89
  let p91 := prodP p74 p90
  let p92 := plus p73 p91
  let p93 := sqP p90
  let p94 := prodP (pc (2)) p93
  let p95 := plus p92 p94
  let p96 := prodP (pc (4*(k:Int))) px
  let p97 := prodP p96 py
  let p98 := prodP p97 p71
  let p99 := prodP (pc (2*(k:Int))) p2
  let p100 := prodP (pc (8*(k:Int))) px
  let p101 := prodP p100 py
  let p102 := plus p99 p101
  let p103 := prodP (pc (12*(w.center:Int))) p9
  let p104 := plus p102 p103
  let p105 := prodP p104 p90
  let p106 := plus p98 p105
  let p107 := prodP (pc (4*(k:Int)^2)) p22
  let p108 := prodP p107 py
  let p109 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p2
  let p110 := prodP p109 p9
  let p111 := plus p108 p110
  let p112 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p113 := prodP p112 p30
  let p114 := plus p111 p113
  let p115 := prodP p88 p69
  let p116 := prodP p34 p81
  let p117 := minus p115 p116
  let p118 := prodP p114 p117
  let p119 := plus p106 p118
  let p120 := prodP p119 p117
  let p121 := plus p95 p120
  p121

theorem projectT41111 (k : Nat) (w : Five) :
    Projected k w T4 ⟨true,true,true,true⟩ 20 (packetT41111 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT411110 k w x y).at3 X Y 1*1=(2)*X^2 := by
    simp [eT411110,Line.at3] <;> grind
  have h1 : (eT411111 k w x y).at3 X Y 1*1=(2)*X*Y := by
    simp [eT411111,Line.at3] <;> grind
  have h2 : (eT411112 k w x y).at3 X Y 1*1=(2)*Y^2 := by
    simp [eT411112,Line.at3] <;> grind
  have h3 : (eT411113 k w x y).at3 X Y 1=0 := by
    simp [eT411113,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tm (tc x y (12*(k:Int))) (tx x y)
  have b1 := tm b0 (ty x y)
  have b2 := tq (tx x y)
  have b3 := tm (tc x y (-8*(k:Int))) b2
  have b4 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b5 := tm b4 (ty x y)
  have b6 := ta b3 b5
  have b7 := tm b1 b6
  have b8 := tm (tc x y (6*(k:Int))) b2
  have b9 := tq (ty x y)
  have b10 := tm (tc x y (-12*(w.center:Int))) b9
  have b11 := ta b8 b10
  have b12 := tm (tc x y (-24*(k:Int))) (tx x y)
  have b13 := tm b12 (ty x y)
  have b14 := ta b3 b13
  have b15 := ts b11 b14
  have b16 := tm b15 b11
  have b17 := ta b7 b16
  have b18 := tm b6 b6
  have b19 := ts b17 b18
  have b20 := tq b2
  have b21 := tm (tc x y (-8*(k:Int)^2)) b20
  have b22 := tm b2 (tx x y)
  have b23 := tm (tc x y (-16*(k:Int)^2)) b22
  have b24 := tm b23 (ty x y)
  have b25 := ta b21 b24
  have b26 := tm (tc x y (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 56*(k:Int)^2 - 96*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))) b2
  have b27 := tm b26 b9
  have b28 := ta b25 b27
  have b29 := tm (tc x y (-96*(w.center:Int)*(k:Int))) (tx x y)
  have b30 := tm b9 (ty x y)
  have b31 := tm b29 b30
  have b32 := ta b28 b31
  have b33 := tm (tc x y (2)) b32
  have b34 := ts b19 b33
  have b35 := tm (tc x y (-16*(k:Int))) (tx x y)
  have b36 := tm b35 (ty x y)
  have b37 := tm b36 b32
  have b38 := ts b6 b1
  have b39 := tm (tc x y (8*(k:Int)^2)) b20
  have b40 := tm (tc x y (-4*(k:Int)^2)) b22
  have b41 := tm b40 (ty x y)
  have b42 := ta b39 b41
  have b43 := tm (tc x y (24*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) b2
  have b44 := tm b43 b9
  have b45 := ta b42 b44
  have b46 := tm (tc x y (72*(w.center:Int)*(k:Int))) (tx x y)
  have b47 := tm b46 b30
  have b48 := ta b45 b47
  have b49 := tm b38 b48
  have b50 := ta b37 b49
  have b51 := tm (tc x y (16*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) b2
  have b52 := tm b51 b9
  have b53 := ta b21 b52
  have b54 := ta b53 b31
  have b55 := tm b11 b54
  have b56 := ts b50 b55
  have b57 := tm b34 b56
  have b58 := tm b1 b32
  have b59 := tm b15 b48
  have b60 := ta b58 b59
  have b61 := tm b6 b54
  have b62 := ts b60 b61
  have b63 := tm b36 b6
  have b64 := tm b38 b11
  have b65 := ta b63 b64
  have b66 := tm b11 b6
  have b67 := ts b65 b66
  have b68 := tm (tc x y (2)) b48
  have b69 := ts b67 b68
  have b70 := tm b62 b69
  have b71 := ts b57 b70
  have b72 := tq b71
  have b73 := tm (tc x y (0)) b72
  have b74 := tm (tc x y (2)) b71
  have b75 := tm b36 b14
  have b76 := tm b38 b1
  have b77 := ta b75 b76
  have b78 := tm b11 b36
  have b79 := ts b77 b78
  have b80 := tm (tc x y (2)) b54
  have b81 := ta b79 b80
  have b82 := tm b62 b81
  have b83 := tm b1 b14
  have b84 := tm b15 b1
  have b85 := ta b83 b84
  have b86 := tm b6 b36
  have b87 := ts b85 b86
  have b88 := ta b87 b68
  have b89 := tm b88 b56
  have b90 := ts b82 b89
  have b91 := tm b74 b90
  have b92 := ta b73 b91
  have b93 := tq b90
  have b94 := tm (tc x y (2)) b93
  have b95 := ta b92 b94
  have b96 := tm (tc x y (4*(k:Int))) (tx x y)
  have b97 := tm b96 (ty x y)
  have b98 := tm b97 b71
  have b99 := tm (tc x y (2*(k:Int))) b2
  have b100 := tm (tc x y (8*(k:Int))) (tx x y)
  have b101 := tm b100 (ty x y)
  have b102 := ta b99 b101
  have b103 := tm (tc x y (12*(w.center:Int))) b9
  have b104 := ta b102 b103
  have b105 := tm b104 b90
  have b106 := ta b98 b105
  have b107 := tm (tc x y (4*(k:Int)^2)) b22
  have b108 := tm b107 (ty x y)
  have b109 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b2
  have b110 := tm b109 b9
  have b111 := ta b108 b110
  have b112 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b113 := tm b112 b30
  have b114 := ta b111 b113
  have b115 := tm b88 b69
  have b116 := tm b34 b81
  have b117 := ts b115 b116
  have b118 := tm b114 b117
  have b119 := ta b106 b118
  have b120 := tm b119 b117
  have b121 := ta b95 b120
  rw [← root]
  exact b121
#print axioms projectT41111

end Gate66
