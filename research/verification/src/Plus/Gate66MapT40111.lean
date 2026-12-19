import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT401110 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-8*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((0)*(y^2)),
    ((((-16*(k:Int)^2)*((x^2)*x))*y)+(((-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 40*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))*(x^2))*(y^2)))⟩
private def eT401111 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((4*(k:Int))*x)*y),
    ((((2*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)^2))+(((-4*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT401112 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-16*(k:Int))*x)*y),
    (((-8*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((((-8*(k:Int)^2)*((x^2)^2))+(((16*(k:Int)^2 - 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((-96*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT401113 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (2),
    (1),
    (((4*(k:Int))*x)*y),
    ((((2*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)*x))*y)+(((-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetT40111 (k : Nat) (w : Five) : Packet :=
  let p0 := prodP (pc (4*(k:Int))) px
  let p1 := prodP p0 py
  let p2 := sqP py
  let p3 := prodP (pc (0)) p2
  let p4 := prodP p1 p3
  let p5 := sqP px
  let p6 := prodP (pc (2*(k:Int))) p5
  let p7 := prodP (pc (-4*(k:Int))) px
  let p8 := prodP p7 py
  let p9 := plus p6 p8
  let p10 := prodP (pc (-12*(w.center:Int))) p2
  let p11 := plus p9 p10
  let p12 := prodP (pc (-8*(k:Int))) p5
  let p13 := prodP (pc (-8*(k:Int))) px
  let p14 := prodP p13 py
  let p15 := plus p12 p14
  let p16 := minus p11 p15
  let p17 := prodP p16 p11
  let p18 := plus p4 p17
  let p19 := prodP p3 p15
  let p20 := minus p18 p19
  let p21 := prodP p5 px
  let p22 := prodP (pc (-16*(k:Int)^2)) p21
  let p23 := prodP p22 py
  let p24 := prodP (pc (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 40*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))) p5
  let p25 := prodP p24 p2
  let p26 := plus p23 p25
  let p27 := prodP (pc (2)) p26
  let p28 := minus p20 p27
  let p29 := prodP (pc (-16*(k:Int))) px
  let p30 := prodP p29 py
  let p31 := prodP p30 p26
  let p32 := minus p15 p1
  let p33 := sqP p5
  let p34 := prodP (pc (4*(k:Int)^2)) p33
  let p35 := prodP (pc (-4*(k:Int)^2)) p21
  let p36 := prodP p35 py
  let p37 := plus p34 p36
  let p38 := prodP (pc (24*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p5
  let p39 := prodP p38 p2
  let p40 := plus p37 p39
  let p41 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p42 := prodP p2 py
  let p43 := prodP p41 p42
  let p44 := plus p40 p43
  let p45 := prodP p32 p44
  let p46 := plus p31 p45
  let p47 := prodP (pc (-8*(k:Int)^2)) p33
  let p48 := prodP (pc (16*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) p5
  let p49 := prodP p48 p2
  let p50 := plus p47 p49
  let p51 := prodP (pc (-96*(w.center:Int)*(k:Int))) px
  let p52 := prodP p51 p42
  let p53 := plus p50 p52
  let p54 := prodP p11 p53
  let p55 := minus p46 p54
  let p56 := prodP p28 p55
  let p57 := prodP p1 p26
  let p58 := prodP p16 p44
  let p59 := plus p57 p58
  let p60 := prodP p3 p53
  let p61 := minus p59 p60
  let p62 := prodP p30 p3
  let p63 := prodP p32 p11
  let p64 := plus p62 p63
  let p65 := prodP p11 p15
  let p66 := minus p64 p65
  let p67 := prodP (pc (2)) p44
  let p68 := minus p66 p67
  let p69 := prodP p61 p68
  let p70 := minus p56 p69
  let p71 := sqP p70
  let p72 := prodP (pc (0)) p71
  let p73 := prodP (pc (2)) p70
  let p74 := prodP p30 p15
  let p75 := prodP p32 p1
  let p76 := plus p74 p75
  let p77 := prodP p11 p30
  let p78 := minus p76 p77
  let p79 := prodP (pc (2)) p53
  let p80 := plus p78 p79
  let p81 := prodP p61 p80
  let p82 := prodP p1 p15
  let p83 := prodP p16 p1
  let p84 := plus p82 p83
  let p85 := prodP p3 p30
  let p86 := minus p84 p85
  let p87 := plus p86 p67
  let p88 := prodP p87 p55
  let p89 := minus p81 p88
  let p90 := prodP p73 p89
  let p91 := plus p72 p90
  let p92 := sqP p89
  let p93 := prodP (pc (1)) p92
  let p94 := plus p91 p93
  let p95 := prodP p1 p70
  let p96 := prodP (pc (8*(k:Int))) px
  let p97 := prodP p96 py
  let p98 := plus p6 p97
  let p99 := prodP (pc (12*(w.center:Int))) p2
  let p100 := plus p98 p99
  let p101 := prodP p100 p89
  let p102 := plus p95 p101
  let p103 := prodP (pc (4*(k:Int)^2)) p21
  let p104 := prodP p103 py
  let p105 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p5
  let p106 := prodP p105 p2
  let p107 := plus p104 p106
  let p108 := plus p107 p43
  let p109 := prodP p87 p68
  let p110 := prodP p28 p80
  let p111 := minus p109 p110
  let p112 := prodP p108 p111
  let p113 := plus p102 p112
  let p114 := prodP p113 p111
  let p115 := plus p94 p114
  p115

theorem projectT40111 (k : Nat) (w : Five) :
    Projected k w T4 ⟨false,true,true,true⟩ 20 (packetT40111 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT401110 k w x y).at3 X Y 1*1=(2)*X^2 := by
    simp [eT401110,Line.at3] <;> grind
  have h1 : (eT401111 k w x y).at3 X Y 1*1=(2)*X*Y := by
    simp [eT401111,Line.at3] <;> grind
  have h2 : (eT401112 k w x y).at3 X Y 1*1=(2)*Y^2 := by
    simp [eT401112,Line.at3] <;> grind
  have h3 : (eT401113 k w x y).at3 X Y 1=0 := by
    simp [eT401113,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tm (tc x y (4*(k:Int))) (tx x y)
  have b1 := tm b0 (ty x y)
  have b2 := tq (ty x y)
  have b3 := tm (tc x y (0)) b2
  have b4 := tm b1 b3
  have b5 := tq (tx x y)
  have b6 := tm (tc x y (2*(k:Int))) b5
  have b7 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b8 := tm b7 (ty x y)
  have b9 := ta b6 b8
  have b10 := tm (tc x y (-12*(w.center:Int))) b2
  have b11 := ta b9 b10
  have b12 := tm (tc x y (-8*(k:Int))) b5
  have b13 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b14 := tm b13 (ty x y)
  have b15 := ta b12 b14
  have b16 := ts b11 b15
  have b17 := tm b16 b11
  have b18 := ta b4 b17
  have b19 := tm b3 b15
  have b20 := ts b18 b19
  have b21 := tm b5 (tx x y)
  have b22 := tm (tc x y (-16*(k:Int)^2)) b21
  have b23 := tm b22 (ty x y)
  have b24 := tm (tc x y (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 40*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))) b5
  have b25 := tm b24 b2
  have b26 := ta b23 b25
  have b27 := tm (tc x y (2)) b26
  have b28 := ts b20 b27
  have b29 := tm (tc x y (-16*(k:Int))) (tx x y)
  have b30 := tm b29 (ty x y)
  have b31 := tm b30 b26
  have b32 := ts b15 b1
  have b33 := tq b5
  have b34 := tm (tc x y (4*(k:Int)^2)) b33
  have b35 := tm (tc x y (-4*(k:Int)^2)) b21
  have b36 := tm b35 (ty x y)
  have b37 := ta b34 b36
  have b38 := tm (tc x y (24*(w.bottom:Int)*(k:Int) - 16*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b5
  have b39 := tm b38 b2
  have b40 := ta b37 b39
  have b41 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b42 := tm b2 (ty x y)
  have b43 := tm b41 b42
  have b44 := ta b40 b43
  have b45 := tm b32 b44
  have b46 := ta b31 b45
  have b47 := tm (tc x y (-8*(k:Int)^2)) b33
  have b48 := tm (tc x y (16*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) b5
  have b49 := tm b48 b2
  have b50 := ta b47 b49
  have b51 := tm (tc x y (-96*(w.center:Int)*(k:Int))) (tx x y)
  have b52 := tm b51 b42
  have b53 := ta b50 b52
  have b54 := tm b11 b53
  have b55 := ts b46 b54
  have b56 := tm b28 b55
  have b57 := tm b1 b26
  have b58 := tm b16 b44
  have b59 := ta b57 b58
  have b60 := tm b3 b53
  have b61 := ts b59 b60
  have b62 := tm b30 b3
  have b63 := tm b32 b11
  have b64 := ta b62 b63
  have b65 := tm b11 b15
  have b66 := ts b64 b65
  have b67 := tm (tc x y (2)) b44
  have b68 := ts b66 b67
  have b69 := tm b61 b68
  have b70 := ts b56 b69
  have b71 := tq b70
  have b72 := tm (tc x y (0)) b71
  have b73 := tm (tc x y (2)) b70
  have b74 := tm b30 b15
  have b75 := tm b32 b1
  have b76 := ta b74 b75
  have b77 := tm b11 b30
  have b78 := ts b76 b77
  have b79 := tm (tc x y (2)) b53
  have b80 := ta b78 b79
  have b81 := tm b61 b80
  have b82 := tm b1 b15
  have b83 := tm b16 b1
  have b84 := ta b82 b83
  have b85 := tm b3 b30
  have b86 := ts b84 b85
  have b87 := ta b86 b67
  have b88 := tm b87 b55
  have b89 := ts b81 b88
  have b90 := tm b73 b89
  have b91 := ta b72 b90
  have b92 := tq b89
  have b93 := tm (tc x y (1)) b92
  have b94 := ta b91 b93
  have b95 := tm b1 b70
  have b96 := tm (tc x y (8*(k:Int))) (tx x y)
  have b97 := tm b96 (ty x y)
  have b98 := ta b6 b97
  have b99 := tm (tc x y (12*(w.center:Int))) b2
  have b100 := ta b98 b99
  have b101 := tm b100 b89
  have b102 := ta b95 b101
  have b103 := tm (tc x y (4*(k:Int)^2)) b21
  have b104 := tm b103 (ty x y)
  have b105 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b5
  have b106 := tm b105 b2
  have b107 := ta b104 b106
  have b108 := ta b107 b43
  have b109 := tm b87 b68
  have b110 := tm b28 b80
  have b111 := ts b109 b110
  have b112 := tm b108 b111
  have b113 := ta b102 b112
  have b114 := tm b113 b111
  have b115 := ta b94 b114
  rw [← root]
  exact b115
#print axioms projectT40111

end Gate66
