import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eP200010 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-8*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y)),
    ((0)*(y^2)),
    ((((-16*(k:Int)^2)*((x^2)*x))*y)+(((-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 40*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))*(x^2))*(y^2)))⟩
private def eP200011 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((-4*(k:Int))*x)*y),
    ((((-4*(k:Int))*x)*y)+((-12*(w.center:Int))*(y^2))),
    ((((24*(w.bottom:Int)*(k:Int) - 4*(k:Int)^2)*(x^2))*(y^2))+(((-24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eP200012 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((-8*(k:Int))*(x^2)),
    (((-8*(k:Int))*(x^2))+(((16*(k:Int))*x)*y)),
    ((((-8*(k:Int)^2)*((x^2)^2))+(((16*(k:Int)^2)*((x^2)*x))*y))+(((-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eP200013 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (2),
    (0),
    (((4*(k:Int))*x)*y),
    ((((4*(k:Int))*x)*y)+((12*(w.center:Int))*(y^2))),
    ((((-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)*(x^2))*(y^2))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩

def packetP20001 (k : Nat) (w : Five) : Packet :=
  let p0 := prodP (pc (-4*(k:Int))) px
  let p1 := prodP p0 py
  let p2 := sqP py
  let p3 := prodP (pc (0)) p2
  let p4 := prodP p1 p3
  let p5 := prodP (pc (-12*(w.center:Int))) p2
  let p6 := plus p1 p5
  let p7 := sqP px
  let p8 := prodP (pc (-8*(k:Int))) p7
  let p9 := prodP (pc (-8*(k:Int))) px
  let p10 := prodP p9 py
  let p11 := plus p8 p10
  let p12 := minus p6 p11
  let p13 := prodP p12 p6
  let p14 := plus p4 p13
  let p15 := prodP (pc (16*(k:Int))) px
  let p16 := prodP p15 py
  let p17 := plus p8 p16
  let p18 := prodP p3 p17
  let p19 := minus p14 p18
  let p20 := prodP p7 px
  let p21 := prodP (pc (-16*(k:Int)^2)) p20
  let p22 := prodP p21 py
  let p23 := prodP (pc (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 40*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))) p7
  let p24 := prodP p23 p2
  let p25 := plus p22 p24
  let p26 := prodP (pc (2)) p25
  let p27 := minus p19 p26
  let p28 := prodP p8 p25
  let p29 := minus p17 p1
  let p30 := prodP (pc (24*(w.bottom:Int)*(k:Int) - 4*(k:Int)^2)) p7
  let p31 := prodP p30 p2
  let p32 := prodP (pc (-24*(w.center:Int)*(k:Int))) px
  let p33 := prodP p2 py
  let p34 := prodP p32 p33
  let p35 := plus p31 p34
  let p36 := prodP p29 p35
  let p37 := plus p28 p36
  let p38 := sqP p7
  let p39 := prodP (pc (-8*(k:Int)^2)) p38
  let p40 := prodP (pc (16*(k:Int)^2)) p20
  let p41 := prodP p40 py
  let p42 := plus p39 p41
  let p43 := prodP (pc (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) p7
  let p44 := prodP p43 p2
  let p45 := plus p42 p44
  let p46 := prodP p6 p45
  let p47 := minus p37 p46
  let p48 := prodP p27 p47
  let p49 := prodP p1 p25
  let p50 := prodP p12 p35
  let p51 := plus p49 p50
  let p52 := prodP p3 p45
  let p53 := minus p51 p52
  let p54 := prodP p8 p3
  let p55 := prodP p29 p6
  let p56 := plus p54 p55
  let p57 := prodP p6 p17
  let p58 := minus p56 p57
  let p59 := prodP (pc (2)) p35
  let p60 := minus p58 p59
  let p61 := prodP p53 p60
  let p62 := minus p48 p61
  let p63 := sqP p62
  let p64 := prodP (pc (0)) p63
  let p65 := prodP (pc (2)) p62
  let p66 := prodP p8 p11
  let p67 := prodP p29 p1
  let p68 := plus p66 p67
  let p69 := prodP p6 p8
  let p70 := minus p68 p69
  let p71 := prodP (pc (2)) p45
  let p72 := plus p70 p71
  let p73 := prodP p53 p72
  let p74 := prodP p1 p11
  let p75 := prodP p12 p1
  let p76 := plus p74 p75
  let p77 := prodP p3 p8
  let p78 := minus p76 p77
  let p79 := plus p78 p59
  let p80 := prodP p79 p47
  let p81 := minus p73 p80
  let p82 := prodP p65 p81
  let p83 := plus p64 p82
  let p84 := sqP p81
  let p85 := prodP (pc (0)) p84
  let p86 := plus p83 p85
  let p87 := prodP (pc (4*(k:Int))) px
  let p88 := prodP p87 py
  let p89 := prodP p88 p62
  let p90 := prodP (pc (12*(w.center:Int))) p2
  let p91 := plus p88 p90
  let p92 := prodP p91 p81
  let p93 := plus p89 p92
  let p94 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)) p7
  let p95 := prodP p94 p2
  let p96 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p97 := prodP p96 p33
  let p98 := plus p95 p97
  let p99 := prodP p79 p60
  let p100 := prodP p27 p72
  let p101 := minus p99 p100
  let p102 := prodP p98 p101
  let p103 := plus p93 p102
  let p104 := prodP p103 p101
  let p105 := plus p86 p104
  p105

theorem projectP20001 (k : Nat) (w : Five) :
    Projected k w P2 ⟨false,false,false,true⟩ 20 (packetP20001 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eP200010 k w x y).at3 X Y 1*1=(2)*X^2 := by
    simp [eP200010,Line.at3] <;> grind
  have h1 : (eP200011 k w x y).at3 X Y 1*1=(2)*X*Y := by
    simp [eP200011,Line.at3] <;> grind
  have h2 : (eP200012 k w x y).at3 X Y 1*1=(2)*Y^2 := by
    simp [eP200012,Line.at3] <;> grind
  have h3 : (eP200013 k w x y).at3 X Y 1=0 := by
    simp [eP200013,Conic.at3] <;> grind
  have root := rankThree (by decide : (1:Int)≠0) h0 h1 h2 h3
  have b0 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b1 := tm b0 (ty x y)
  have b2 := tq (ty x y)
  have b3 := tm (tc x y (0)) b2
  have b4 := tm b1 b3
  have b5 := tm (tc x y (-12*(w.center:Int))) b2
  have b6 := ta b1 b5
  have b7 := tq (tx x y)
  have b8 := tm (tc x y (-8*(k:Int))) b7
  have b9 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b10 := tm b9 (ty x y)
  have b11 := ta b8 b10
  have b12 := ts b6 b11
  have b13 := tm b12 b6
  have b14 := ta b4 b13
  have b15 := tm (tc x y (16*(k:Int))) (tx x y)
  have b16 := tm b15 (ty x y)
  have b17 := ta b8 b16
  have b18 := tm b3 b17
  have b19 := ts b14 b18
  have b20 := tm b7 (tx x y)
  have b21 := tm (tc x y (-16*(k:Int)^2)) b20
  have b22 := tm b21 (ty x y)
  have b23 := tm (tc x y (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 40*(k:Int)^2 - 48*(k:Int)*(w.right:Int) - 48*(k:Int)*(w.top:Int))) b7
  have b24 := tm b23 b2
  have b25 := ta b22 b24
  have b26 := tm (tc x y (2)) b25
  have b27 := ts b19 b26
  have b28 := tm b8 b25
  have b29 := ts b17 b1
  have b30 := tm (tc x y (24*(w.bottom:Int)*(k:Int) - 4*(k:Int)^2)) b7
  have b31 := tm b30 b2
  have b32 := tm (tc x y (-24*(w.center:Int)*(k:Int))) (tx x y)
  have b33 := tm b2 (ty x y)
  have b34 := tm b32 b33
  have b35 := ta b31 b34
  have b36 := tm b29 b35
  have b37 := ta b28 b36
  have b38 := tq b7
  have b39 := tm (tc x y (-8*(k:Int)^2)) b38
  have b40 := tm (tc x y (16*(k:Int)^2)) b20
  have b41 := tm b40 (ty x y)
  have b42 := ta b39 b41
  have b43 := tm (tc x y (-48*(w.center:Int)*(k:Int) - 48*(w.bottom:Int)*(k:Int) + 24*(k:Int)^2 - 48*(k:Int)*(w.right:Int))) b7
  have b44 := tm b43 b2
  have b45 := ta b42 b44
  have b46 := tm b6 b45
  have b47 := ts b37 b46
  have b48 := tm b27 b47
  have b49 := tm b1 b25
  have b50 := tm b12 b35
  have b51 := ta b49 b50
  have b52 := tm b3 b45
  have b53 := ts b51 b52
  have b54 := tm b8 b3
  have b55 := tm b29 b6
  have b56 := ta b54 b55
  have b57 := tm b6 b17
  have b58 := ts b56 b57
  have b59 := tm (tc x y (2)) b35
  have b60 := ts b58 b59
  have b61 := tm b53 b60
  have b62 := ts b48 b61
  have b63 := tq b62
  have b64 := tm (tc x y (0)) b63
  have b65 := tm (tc x y (2)) b62
  have b66 := tm b8 b11
  have b67 := tm b29 b1
  have b68 := ta b66 b67
  have b69 := tm b6 b8
  have b70 := ts b68 b69
  have b71 := tm (tc x y (2)) b45
  have b72 := ta b70 b71
  have b73 := tm b53 b72
  have b74 := tm b1 b11
  have b75 := tm b12 b1
  have b76 := ta b74 b75
  have b77 := tm b3 b8
  have b78 := ts b76 b77
  have b79 := ta b78 b59
  have b80 := tm b79 b47
  have b81 := ts b73 b80
  have b82 := tm b65 b81
  have b83 := ta b64 b82
  have b84 := tq b81
  have b85 := tm (tc x y (0)) b84
  have b86 := ta b83 b85
  have b87 := tm (tc x y (4*(k:Int))) (tx x y)
  have b88 := tm b87 (ty x y)
  have b89 := tm b88 b62
  have b90 := tm (tc x y (12*(w.center:Int))) b2
  have b91 := ta b88 b90
  have b92 := tm b91 b81
  have b93 := ta b89 b92
  have b94 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)) b7
  have b95 := tm b94 b2
  have b96 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b97 := tm b96 b33
  have b98 := ta b95 b97
  have b99 := tm b79 b60
  have b100 := tm b27 b72
  have b101 := ts b99 b100
  have b102 := tm b98 b101
  have b103 := ta b93 b102
  have b104 := tm b103 b101
  have b105 := ta b86 b104
  rw [← root]
  exact b105
#print axioms projectP20001

end Gate66
