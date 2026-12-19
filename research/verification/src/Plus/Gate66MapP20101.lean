import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP201010 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((8*(k:Int))*(x^2))+(((8*(k:Int))*x)*y)),
    ((0)*(y^2)),
    ((((16*(k:Int)^2)*((x^2)*x))*y)+(((48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 40*(k:Int)^2 + 48*(k:Int)*(w.right:Int) + 48*(k:Int)*(w.top:Int))*(x^2))*(y^2)))⟩
private def eP201011 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-4*(k:Int))*(x^2))+((12*(w.center:Int))*(y^2))),
    ((((4*(k:Int))*x)*y)+((12*(w.center:Int))*(y^2))),
    ((((((-8*(k:Int)^2)*((x^2)*x))*y)+(((-24*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((36*(w.center:Int)^2)*((y^2)^2)))⟩
private def eP201012 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((8*(k:Int))*(x^2)),
    (((8*(k:Int))*(x^2))+(((-16*(k:Int))*x)*y)),
    ((((8*(k:Int)^2)*((x^2)^2))+(((-16*(k:Int)^2)*((x^2)*x))*y))+(((48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eP201013 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(1),
    (2),
    (0),
    ((((4*(k:Int))*x)*y)+((12*(w.center:Int))*(y^2))),
    ((((4*(k:Int))*x)*y)+((12*(w.center:Int))*(y^2))),
    (((((-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)*(x^2))*(y^2))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((36*(w.center:Int)^2)*((y^2)^2)))⟩

def packetP20101 (k : Nat) (w : Five) : Packet :=
  let p0 := sqP px
  let p1 := prodP (pc (-4*(k:Int))) p0
  let p2 := sqP py
  let p3 := prodP (pc (12*(w.center:Int))) p2
  let p4 := plus p1 p3
  let p5 := prodP (pc (0)) p2
  let p6 := prodP p4 p5
  let p7 := prodP (pc (4*(k:Int))) px
  let p8 := prodP p7 py
  let p9 := plus p8 p3
  let p10 := prodP (pc (8*(k:Int))) p0
  let p11 := prodP (pc (8*(k:Int))) px
  let p12 := prodP p11 py
  let p13 := plus p10 p12
  let p14 := minus p9 p13
  let p15 := prodP p14 p9
  let p16 := plus p6 p15
  let p17 := prodP (pc (-16*(k:Int))) px
  let p18 := prodP p17 py
  let p19 := plus p10 p18
  let p20 := prodP p5 p19
  let p21 := minus p16 p20
  let p22 := prodP p0 px
  let p23 := prodP (pc (16*(k:Int)^2)) p22
  let p24 := prodP p23 py
  let p25 := prodP (pc (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 40*(k:Int)^2 + 48*(k:Int)*(w.right:Int) + 48*(k:Int)*(w.top:Int))) p0
  let p26 := prodP p25 p2
  let p27 := plus p24 p26
  let p28 := prodP (pc (-2)) p27
  let p29 := minus p21 p28
  let p30 := prodP p10 p27
  let p31 := minus p19 p4
  let p32 := prodP (pc (-8*(k:Int)^2)) p22
  let p33 := prodP p32 py
  let p34 := prodP (pc (-24*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) p0
  let p35 := prodP p34 p2
  let p36 := plus p33 p35
  let p37 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p38 := prodP p2 py
  let p39 := prodP p37 p38
  let p40 := plus p36 p39
  let p41 := sqP p2
  let p42 := prodP (pc (36*(w.center:Int)^2)) p41
  let p43 := plus p40 p42
  let p44 := prodP p31 p43
  let p45 := plus p30 p44
  let p46 := sqP p0
  let p47 := prodP (pc (8*(k:Int)^2)) p46
  let p48 := prodP (pc (-16*(k:Int)^2)) p22
  let p49 := prodP p48 py
  let p50 := plus p47 p49
  let p51 := prodP (pc (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) p0
  let p52 := prodP p51 p2
  let p53 := plus p50 p52
  let p54 := prodP p9 p53
  let p55 := minus p45 p54
  let p56 := prodP p29 p55
  let p57 := prodP p4 p27
  let p58 := prodP p14 p43
  let p59 := plus p57 p58
  let p60 := prodP p5 p53
  let p61 := minus p59 p60
  let p62 := prodP p10 p5
  let p63 := prodP p31 p9
  let p64 := plus p62 p63
  let p65 := prodP p9 p19
  let p66 := minus p64 p65
  let p67 := prodP (pc (-2)) p43
  let p68 := minus p66 p67
  let p69 := prodP p61 p68
  let p70 := minus p56 p69
  let p71 := sqP p70
  let p72 := prodP (pc (1)) p71
  let p73 := prodP (pc (2)) p70
  let p74 := prodP p10 p13
  let p75 := prodP p31 p4
  let p76 := plus p74 p75
  let p77 := prodP p9 p10
  let p78 := minus p76 p77
  let p79 := prodP (pc (-2)) p53
  let p80 := plus p78 p79
  let p81 := prodP p61 p80
  let p82 := prodP p4 p13
  let p83 := prodP p14 p4
  let p84 := plus p82 p83
  let p85 := prodP p5 p10
  let p86 := minus p84 p85
  let p87 := plus p86 p67
  let p88 := prodP p87 p55
  let p89 := minus p81 p88
  let p90 := prodP p73 p89
  let p91 := plus p72 p90
  let p92 := sqP p89
  let p93 := prodP (pc (0)) p92
  let p94 := plus p91 p93
  let p95 := prodP p9 p70
  let p96 := prodP p9 p89
  let p97 := plus p95 p96
  let p98 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)) p0
  let p99 := prodP p98 p2
  let p100 := plus p99 p39
  let p101 := plus p100 p42
  let p102 := prodP p87 p68
  let p103 := prodP p29 p80
  let p104 := minus p102 p103
  let p105 := prodP p101 p104
  let p106 := plus p97 p105
  let p107 := prodP p106 p104
  let p108 := plus p94 p107
  p108

theorem projectP20101 (k : Nat) (w : Five) :
    Projected k w P2 ⟨false,true,false,true⟩ 20 (packetP20101 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP201010 k w x y).at3 X Y 1*1=(-2)*X^2 := by
    simp [eP201010,Line.at3] <;> grind
  have h1 : (eP201011 k w x y).at3 X Y 1*1=(-2)*X*Y := by
    simp [eP201011,Line.at3] <;> grind
  have h2 : (eP201012 k w x y).at3 X Y 1*1=(-2)*Y^2 := by
    simp [eP201012,Line.at3] <;> grind
  have h3 : (eP201013 k w x y).at3 X Y 1=0 := by
    simp [eP201013,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tq (tx x y)
  have b1 := tm (tc x y (-4*(k:Int))) b0
  have b2 := tq (ty x y)
  have b3 := tm (tc x y (12*(w.center:Int))) b2
  have b4 := ta b1 b3
  have b5 := tm (tc x y (0)) b2
  have b6 := tm b4 b5
  have b7 := tm (tc x y (4*(k:Int))) (tx x y)
  have b8 := tm b7 (ty x y)
  have b9 := ta b8 b3
  have b10 := tm (tc x y (8*(k:Int))) b0
  have b11 := tm (tc x y (8*(k:Int))) (tx x y)
  have b12 := tm b11 (ty x y)
  have b13 := ta b10 b12
  have b14 := ts b9 b13
  have b15 := tm b14 b9
  have b16 := ta b6 b15
  have b17 := tm (tc x y (-16*(k:Int))) (tx x y)
  have b18 := tm b17 (ty x y)
  have b19 := ta b10 b18
  have b20 := tm b5 b19
  have b21 := ts b16 b20
  have b22 := tm b0 (tx x y)
  have b23 := tm (tc x y (16*(k:Int)^2)) b22
  have b24 := tm b23 (ty x y)
  have b25 := tm (tc x y (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 40*(k:Int)^2 + 48*(k:Int)*(w.right:Int) + 48*(k:Int)*(w.top:Int))) b0
  have b26 := tm b25 b2
  have b27 := ta b24 b26
  have b28 := tm (tc x y (-2)) b27
  have b29 := ts b21 b28
  have b30 := tm b10 b27
  have b31 := ts b19 b4
  have b32 := tm (tc x y (-8*(k:Int)^2)) b22
  have b33 := tm b32 (ty x y)
  have b34 := tm (tc x y (-24*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 24*(k:Int)*(w.right:Int) - 24*(k:Int)*(w.top:Int))) b0
  have b35 := tm b34 b2
  have b36 := ta b33 b35
  have b37 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b38 := tm b2 (ty x y)
  have b39 := tm b37 b38
  have b40 := ta b36 b39
  have b41 := tq b2
  have b42 := tm (tc x y (36*(w.center:Int)^2)) b41
  have b43 := ta b40 b42
  have b44 := tm b31 b43
  have b45 := ta b30 b44
  have b46 := tq b0
  have b47 := tm (tc x y (8*(k:Int)^2)) b46
  have b48 := tm (tc x y (-16*(k:Int)^2)) b22
  have b49 := tm b48 (ty x y)
  have b50 := ta b47 b49
  have b51 := tm (tc x y (48*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 48*(k:Int)*(w.right:Int))) b0
  have b52 := tm b51 b2
  have b53 := ta b50 b52
  have b54 := tm b9 b53
  have b55 := ts b45 b54
  have b56 := tm b29 b55
  have b57 := tm b4 b27
  have b58 := tm b14 b43
  have b59 := ta b57 b58
  have b60 := tm b5 b53
  have b61 := ts b59 b60
  have b62 := tm b10 b5
  have b63 := tm b31 b9
  have b64 := ta b62 b63
  have b65 := tm b9 b19
  have b66 := ts b64 b65
  have b67 := tm (tc x y (-2)) b43
  have b68 := ts b66 b67
  have b69 := tm b61 b68
  have b70 := ts b56 b69
  have b71 := tq b70
  have b72 := tm (tc x y (1)) b71
  have b73 := tm (tc x y (2)) b70
  have b74 := tm b10 b13
  have b75 := tm b31 b4
  have b76 := ta b74 b75
  have b77 := tm b9 b10
  have b78 := ts b76 b77
  have b79 := tm (tc x y (-2)) b53
  have b80 := ta b78 b79
  have b81 := tm b61 b80
  have b82 := tm b4 b13
  have b83 := tm b14 b4
  have b84 := ta b82 b83
  have b85 := tm b5 b10
  have b86 := ts b84 b85
  have b87 := ta b86 b67
  have b88 := tm b87 b55
  have b89 := ts b81 b88
  have b90 := tm b73 b89
  have b91 := ta b72 b90
  have b92 := tq b89
  have b93 := tm (tc x y (0)) b92
  have b94 := ta b91 b93
  have b95 := tm b9 b70
  have b96 := tm b9 b89
  have b97 := ta b95 b96
  have b98 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)) b0
  have b99 := tm b98 b2
  have b100 := ta b99 b39
  have b101 := ta b100 b42
  have b102 := tm b87 b68
  have b103 := tm b29 b80
  have b104 := ts b102 b103
  have b105 := tm b101 b104
  have b106 := ta b97 b105
  have b107 := tm b106 b104
  have b108 := ta b94 b107
  rw [← root]
  exact b108
#print axioms projectP20101

end Gate66
