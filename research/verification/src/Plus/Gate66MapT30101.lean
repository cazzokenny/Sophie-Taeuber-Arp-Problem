import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT301010 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(1),
    (0),
    (-1),
    ((((-2*(k:Int))*(x^2))+(((-8*(k:Int))*x)*y))+((12*(w.center:Int))*(y^2))),
    (((-4*(k:Int))*(x^2))+(((-4*(k:Int))*x)*y)),
    (((((-3*(k:Int)^2)*((x^2)^2))+(((-12*(w.center:Int)*(k:Int) + 8*(k:Int)^2 - 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((-48*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((36*(w.center:Int)^2)*((y^2)^2)))⟩
private def eT301011 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (2),
    (2),
    (((4*(k:Int))*x)*y),
    ((((2*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((12*(w.center:Int))*(y^2))),
    (((((4*(k:Int)^2)*((x^2)*x))*y)+(((-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))⟩
private def eT301012 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((2*(k:Int))*(x^2))+((-12*(w.center:Int))*(y^2))),
    (((2*(k:Int))*(x^2))+((-12*(w.center:Int))*(y^2))),
    ((((((3*(k:Int)^2)*((x^2)^2))+(((-4*(k:Int)^2)*((x^2)*x))*y))+(((-12*(w.center:Int)*(k:Int) - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩

def packetT30101 (k : Nat) (w : Five) : Packet :=
  let p0 := neg (pc (0))
  let p1 := sqP px
  let p2 := sqP p1
  let p3 := prodP (pc (3*(k:Int)^2)) p2
  let p4 := prodP p1 px
  let p5 := prodP (pc (-4*(k:Int)^2)) p4
  let p6 := prodP p5 py
  let p7 := plus p3 p6
  let p8 := prodP (pc (-12*(w.center:Int)*(k:Int) - 24*(k:Int)*(w.top:Int))) p1
  let p9 := sqP py
  let p10 := prodP p8 p9
  let p11 := plus p7 p10
  let p12 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p13 := prodP p9 py
  let p14 := prodP p12 p13
  let p15 := plus p11 p14
  let p16 := sqP p9
  let p17 := prodP (pc (-36*(w.center:Int)^2)) p16
  let p18 := plus p15 p17
  let p19 := prodP p0 p18
  let p20 := prodP (pc (2*(k:Int))) p1
  let p21 := prodP (pc (-12*(w.center:Int))) p9
  let p22 := plus p20 p21
  let p23 := prodP p19 p22
  let p24 := prodP (pc (2)) (pc (-1))
  let p25 := prodP p24 p22
  let p26 := prodP p25 p18
  let p27 := plus p23 p26
  let p28 := prodP (pc (-2*(k:Int))) p1
  let p29 := prodP (pc (-8*(k:Int))) px
  let p30 := prodP p29 py
  let p31 := plus p28 p30
  let p32 := prodP (pc (12*(w.center:Int))) p9
  let p33 := plus p31 p32
  let p34 := sqP p22
  let p35 := prodP p33 p34
  let p36 := plus p27 p35
  let p37 := prodP (pc (-4*(k:Int))) p1
  let p38 := prodP (pc (-4*(k:Int))) px
  let p39 := prodP p38 py
  let p40 := plus p37 p39
  let p41 := prodP p40 p22
  let p42 := prodP p41 p22
  let p43 := minus p36 p42
  let p44 := sqP p18
  let p45 := prodP (pc (2)) p44
  let p46 := prodP (pc (8*(k:Int))) px
  let p47 := prodP p46 py
  let p48 := plus p20 p47
  let p49 := plus p48 p32
  let p50 := prodP p49 p18
  let p51 := prodP p50 p22
  let p52 := minus p45 p51
  let p53 := prodP (pc (4*(k:Int)^2)) p4
  let p54 := prodP p53 py
  let p55 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p1
  let p56 := prodP p55 p9
  let p57 := plus p54 p56
  let p58 := plus p57 p14
  let p59 := prodP p58 p34
  let p60 := plus p52 p59
  let p61 := prodP p43 p60
  let p62 := prodP (pc (-1)) p44
  let p63 := prodP p40 p18
  let p64 := prodP p63 p22
  let p65 := minus p62 p64
  let p66 := prodP (pc (-3*(k:Int)^2)) p2
  let p67 := prodP (pc (-12*(w.center:Int)*(k:Int) + 8*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) p1
  let p68 := prodP p67 p9
  let p69 := plus p66 p68
  let p70 := prodP (pc (-48*(w.center:Int)*(k:Int))) px
  let p71 := prodP p70 p13
  let p72 := plus p69 p71
  let p73 := prodP (pc (36*(w.center:Int)^2)) p16
  let p74 := plus p72 p73
  let p75 := prodP p74 p34
  let p76 := plus p65 p75
  let p77 := neg (pc (2))
  let p78 := prodP p77 p18
  let p79 := prodP p78 p22
  let p80 := prodP (pc (2)) (pc (2))
  let p81 := prodP p80 p22
  let p82 := prodP p81 p18
  let p83 := plus p79 p82
  let p84 := prodP (pc (4*(k:Int))) px
  let p85 := prodP p84 py
  let p86 := prodP p85 p34
  let p87 := plus p83 p86
  let p88 := prodP p49 p22
  let p89 := prodP p88 p22
  let p90 := minus p87 p89
  let p91 := prodP p76 p90
  let p92 := minus p61 p91
  p92

theorem projectT30101 (k : Nat) (w : Five) :
    Projected k w T3 ⟨false,true,false,true⟩ 14 (packetT30101 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT301010 k w x y).at3 X Y 1=0 := by
    simp [eT301010,Conic.at3] <;> grind
  have h1 : (eT301011 k w x y).at3 X Y 1=0 := by
    simp [eT301011,Conic.at3] <;> grind
  have h2 : (eT301012 k w x y).at3 X Y 1=0 := by
    simp [eT301012,Line.at3] <;> grind
  have l0 : leading (eT301010 k w x y) (eT301012 k w x y)=0 := by
    simp [leading,eT301010,eT301012] <;> grind
  have l1 : leading (eT301011 k w x y) (eT301012 k w x y)=0 := by
    simp [leading,eT301011,eT301012] <;> grind
  have root := afterDrop (by decide : (1:Int)≠0) h2 h0 h1 l0 l1
  have b0 := tn (tc x y (0))
  have b1 := tq (tx x y)
  have b2 := tq b1
  have b3 := tm (tc x y (3*(k:Int)^2)) b2
  have b4 := tm b1 (tx x y)
  have b5 := tm (tc x y (-4*(k:Int)^2)) b4
  have b6 := tm b5 (ty x y)
  have b7 := ta b3 b6
  have b8 := tm (tc x y (-12*(w.center:Int)*(k:Int) - 24*(k:Int)*(w.top:Int))) b1
  have b9 := tq (ty x y)
  have b10 := tm b8 b9
  have b11 := ta b7 b10
  have b12 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b13 := tm b9 (ty x y)
  have b14 := tm b12 b13
  have b15 := ta b11 b14
  have b16 := tq b9
  have b17 := tm (tc x y (-36*(w.center:Int)^2)) b16
  have b18 := ta b15 b17
  have b19 := tm b0 b18
  have b20 := tm (tc x y (2*(k:Int))) b1
  have b21 := tm (tc x y (-12*(w.center:Int))) b9
  have b22 := ta b20 b21
  have b23 := tm b19 b22
  have b24 := tm (tc x y (2)) (tc x y (-1))
  have b25 := tm b24 b22
  have b26 := tm b25 b18
  have b27 := ta b23 b26
  have b28 := tm (tc x y (-2*(k:Int))) b1
  have b29 := tm (tc x y (-8*(k:Int))) (tx x y)
  have b30 := tm b29 (ty x y)
  have b31 := ta b28 b30
  have b32 := tm (tc x y (12*(w.center:Int))) b9
  have b33 := ta b31 b32
  have b34 := tq b22
  have b35 := tm b33 b34
  have b36 := ta b27 b35
  have b37 := tm (tc x y (-4*(k:Int))) b1
  have b38 := tm (tc x y (-4*(k:Int))) (tx x y)
  have b39 := tm b38 (ty x y)
  have b40 := ta b37 b39
  have b41 := tm b40 b22
  have b42 := tm b41 b22
  have b43 := ts b36 b42
  have b44 := tq b18
  have b45 := tm (tc x y (2)) b44
  have b46 := tm (tc x y (8*(k:Int))) (tx x y)
  have b47 := tm b46 (ty x y)
  have b48 := ta b20 b47
  have b49 := ta b48 b32
  have b50 := tm b49 b18
  have b51 := tm b50 b22
  have b52 := ts b45 b51
  have b53 := tm (tc x y (4*(k:Int)^2)) b4
  have b54 := tm b53 (ty x y)
  have b55 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b1
  have b56 := tm b55 b9
  have b57 := ta b54 b56
  have b58 := ta b57 b14
  have b59 := tm b58 b34
  have b60 := ta b52 b59
  have b61 := tm b43 b60
  have b62 := tm (tc x y (-1)) b44
  have b63 := tm b40 b18
  have b64 := tm b63 b22
  have b65 := ts b62 b64
  have b66 := tm (tc x y (-3*(k:Int)^2)) b2
  have b67 := tm (tc x y (-12*(w.center:Int)*(k:Int) + 8*(k:Int)^2 - 24*(k:Int)*(w.right:Int))) b1
  have b68 := tm b67 b9
  have b69 := ta b66 b68
  have b70 := tm (tc x y (-48*(w.center:Int)*(k:Int))) (tx x y)
  have b71 := tm b70 b13
  have b72 := ta b69 b71
  have b73 := tm (tc x y (36*(w.center:Int)^2)) b16
  have b74 := ta b72 b73
  have b75 := tm b74 b34
  have b76 := ta b65 b75
  have b77 := tn (tc x y (2))
  have b78 := tm b77 b18
  have b79 := tm b78 b22
  have b80 := tm (tc x y (2)) (tc x y (2))
  have b81 := tm b80 b22
  have b82 := tm b81 b18
  have b83 := ta b79 b82
  have b84 := tm (tc x y (4*(k:Int))) (tx x y)
  have b85 := tm b84 (ty x y)
  have b86 := tm b85 b34
  have b87 := ta b83 b86
  have b88 := tm b49 b22
  have b89 := tm b88 b22
  have b90 := ts b87 b89
  have b91 := tm b76 b90
  have b92 := ts b61 b91
  rw [← root]
  exact b92
#print axioms projectT30101

end Gate66
