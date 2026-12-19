import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT301000 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-1),
    (0),
    (1),
    ((((-2*(k:Int))*(x^2))+(((4*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((8*(k:Int))*x)*y),
    ((((((-(k:Int)^2)*((x^2)^2))+(((4*(k:Int)^2)*((x^2)*x))*y))+(((-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩
private def eT301001 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(0),
    (-2),
    (-2),
    ((4*(k:Int))*(x^2)),
    ((((2*(k:Int))*(x^2))+(((-12*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    ((((4*(k:Int)^2)*((x^2)^2))+(((-8*(k:Int)^2)*((x^2)*x))*y))+(((24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))⟩
private def eT301002 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨(((2*(k:Int))*(x^2))+((-12*(w.center:Int))*(y^2))),
    (((2*(k:Int))*(x^2))+((-12*(w.center:Int))*(y^2))),
    ((((((3*(k:Int)^2)*((x^2)^2))+(((-4*(k:Int)^2)*((x^2)*x))*y))+(((-12*(w.center:Int)*(k:Int) - 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩

def packetT30100 (k : Nat) (w : Five) : Packet :=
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
  let p24 := prodP (pc (2)) (pc (1))
  let p25 := prodP p24 p22
  let p26 := prodP p25 p18
  let p27 := plus p23 p26
  let p28 := prodP (pc (-2*(k:Int))) p1
  let p29 := prodP (pc (4*(k:Int))) px
  let p30 := prodP p29 py
  let p31 := plus p28 p30
  let p32 := plus p31 p21
  let p33 := sqP p22
  let p34 := prodP p32 p33
  let p35 := plus p27 p34
  let p36 := prodP (pc (8*(k:Int))) px
  let p37 := prodP p36 py
  let p38 := prodP p37 p22
  let p39 := prodP p38 p22
  let p40 := minus p35 p39
  let p41 := sqP p18
  let p42 := prodP (pc (-2)) p41
  let p43 := prodP (pc (-12*(k:Int))) px
  let p44 := prodP p43 py
  let p45 := plus p20 p44
  let p46 := plus p45 p21
  let p47 := prodP p46 p18
  let p48 := prodP p47 p22
  let p49 := minus p42 p48
  let p50 := prodP (pc (4*(k:Int)^2)) p2
  let p51 := prodP (pc (-8*(k:Int)^2)) p4
  let p52 := prodP p51 py
  let p53 := plus p50 p52
  let p54 := prodP (pc (24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p1
  let p55 := prodP p54 p9
  let p56 := plus p53 p55
  let p57 := prodP p56 p33
  let p58 := plus p49 p57
  let p59 := prodP p40 p58
  let p60 := prodP (pc (1)) p41
  let p61 := prodP p37 p18
  let p62 := prodP p61 p22
  let p63 := minus p60 p62
  let p64 := prodP (pc (-(k:Int)^2)) p2
  let p65 := prodP (pc (4*(k:Int)^2)) p4
  let p66 := prodP p65 py
  let p67 := plus p64 p66
  let p68 := prodP (pc (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) p1
  let p69 := prodP p68 p9
  let p70 := plus p67 p69
  let p71 := plus p70 p14
  let p72 := plus p71 p17
  let p73 := prodP p72 p33
  let p74 := plus p63 p73
  let p75 := neg (pc (-2))
  let p76 := prodP p75 p18
  let p77 := prodP p76 p22
  let p78 := prodP (pc (2)) (pc (-2))
  let p79 := prodP p78 p22
  let p80 := prodP p79 p18
  let p81 := plus p77 p80
  let p82 := prodP (pc (4*(k:Int))) p1
  let p83 := prodP p82 p33
  let p84 := plus p81 p83
  let p85 := prodP p46 p22
  let p86 := prodP p85 p22
  let p87 := minus p84 p86
  let p88 := prodP p74 p87
  let p89 := minus p59 p88
  p89

theorem projectT30100 (k : Nat) (w : Five) :
    Projected k w T3 ⟨false,true,false,false⟩ 14 (packetT30100 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT301000 k w x y).at3 X Y 1=0 := by
    simp [eT301000,Conic.at3] <;> grind
  have h1 : (eT301001 k w x y).at3 X Y 1=0 := by
    simp [eT301001,Conic.at3] <;> grind
  have h2 : (eT301002 k w x y).at3 X Y 1=0 := by
    simp [eT301002,Line.at3] <;> grind
  have l0 : leading (eT301000 k w x y) (eT301002 k w x y)=0 := by
    simp [leading,eT301000,eT301002] <;> grind
  have l1 : leading (eT301001 k w x y) (eT301002 k w x y)=0 := by
    simp [leading,eT301001,eT301002] <;> grind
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
  have b24 := tm (tc x y (2)) (tc x y (1))
  have b25 := tm b24 b22
  have b26 := tm b25 b18
  have b27 := ta b23 b26
  have b28 := tm (tc x y (-2*(k:Int))) b1
  have b29 := tm (tc x y (4*(k:Int))) (tx x y)
  have b30 := tm b29 (ty x y)
  have b31 := ta b28 b30
  have b32 := ta b31 b21
  have b33 := tq b22
  have b34 := tm b32 b33
  have b35 := ta b27 b34
  have b36 := tm (tc x y (8*(k:Int))) (tx x y)
  have b37 := tm b36 (ty x y)
  have b38 := tm b37 b22
  have b39 := tm b38 b22
  have b40 := ts b35 b39
  have b41 := tq b18
  have b42 := tm (tc x y (-2)) b41
  have b43 := tm (tc x y (-12*(k:Int))) (tx x y)
  have b44 := tm b43 (ty x y)
  have b45 := ta b20 b44
  have b46 := ta b45 b21
  have b47 := tm b46 b18
  have b48 := tm b47 b22
  have b49 := ts b42 b48
  have b50 := tm (tc x y (4*(k:Int)^2)) b2
  have b51 := tm (tc x y (-8*(k:Int)^2)) b4
  have b52 := tm b51 (ty x y)
  have b53 := ta b50 b52
  have b54 := tm (tc x y (24*(w.center:Int)*(k:Int) + 48*(w.bottom:Int)*(k:Int) - 24*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b1
  have b55 := tm b54 b9
  have b56 := ta b53 b55
  have b57 := tm b56 b33
  have b58 := ta b49 b57
  have b59 := tm b40 b58
  have b60 := tm (tc x y (1)) b41
  have b61 := tm b37 b18
  have b62 := tm b61 b22
  have b63 := ts b60 b62
  have b64 := tm (tc x y (-(k:Int)^2)) b2
  have b65 := tm (tc x y (4*(k:Int)^2)) b4
  have b66 := tm b65 (ty x y)
  have b67 := ta b64 b66
  have b68 := tm (tc x y (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 8*(k:Int)^2)) b1
  have b69 := tm b68 b9
  have b70 := ta b67 b69
  have b71 := ta b70 b14
  have b72 := ta b71 b17
  have b73 := tm b72 b33
  have b74 := ta b63 b73
  have b75 := tn (tc x y (-2))
  have b76 := tm b75 b18
  have b77 := tm b76 b22
  have b78 := tm (tc x y (2)) (tc x y (-2))
  have b79 := tm b78 b22
  have b80 := tm b79 b18
  have b81 := ta b77 b80
  have b82 := tm (tc x y (4*(k:Int))) b1
  have b83 := tm b82 b33
  have b84 := ta b81 b83
  have b85 := tm b46 b22
  have b86 := tm b85 b22
  have b87 := ts b84 b86
  have b88 := tm b74 b87
  have b89 := ts b59 b88
  rw [← root]
  exact b89
#print axioms projectT30100

end Gate66
