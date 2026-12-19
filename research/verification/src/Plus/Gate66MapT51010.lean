import Plus.Gate66Position
open Poly HalfNet Net45 Ring65 Ring65.Shape
namespace Gate66

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {k : Nat} {s a b c d : Int} {w : Five}

private def eT510100 (k : Nat) (w : Five) (x y : Int) : Conic :=
  ⟨(-2),
    (-2),
    (0),
    (((-2*(k:Int))*(x^2))+((-12*(w.center:Int))*(y^2))),
    (((4*(k:Int))*x)*y),
    ((((((-(k:Int)^2)*((x^2)^2))+(((4*(k:Int)^2)*((x^2)*x))*y))+(((-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩
private def eT510101 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((((2*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((-12*(w.center:Int))*(y^2))),
    (((2*(k:Int))*(x^2))+((-12*(w.center:Int))*(y^2))),
    ((((((3*(k:Int)^2)*((x^2)^2))+(((-4*(k:Int)^2)*((x^2)*x))*y))+(((12*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))*(x^2))*(y^2)))+(((24*(w.center:Int)*(k:Int))*x)*((y^2)*y)))+((-36*(w.center:Int)^2)*((y^2)^2)))⟩
private def eT510102 (k : Nat) (w : Five) (x y : Int) : Line :=
  ⟨((0)*(y^2)),
    ((((-2*(k:Int))*(x^2))+(((8*(k:Int))*x)*y))+((12*(w.center:Int))*(y^2))),
    ((((-4*(k:Int)^2)*((x^2)^2))+(((16*(k:Int)^2)*((x^2)*x))*y))+(((-24*(w.bottom:Int)*(k:Int) + 24*(k:Int)*(w.top:Int))*(x^2))*(y^2)))⟩

def packetT51010 (k : Nat) (w : Five) : Packet :=
  let p0 := sqP px
  let p1 := prodP (pc (2*(k:Int))) p0
  let p2 := sqP py
  let p3 := prodP (pc (-12*(w.center:Int))) p2
  let p4 := plus p1 p3
  let p5 := sqP p0
  let p6 := prodP (pc (-4*(k:Int)^2)) p5
  let p7 := prodP p0 px
  let p8 := prodP (pc (16*(k:Int)^2)) p7
  let p9 := prodP p8 py
  let p10 := plus p6 p9
  let p11 := prodP (pc (-24*(w.bottom:Int)*(k:Int) + 24*(k:Int)*(w.top:Int))) p0
  let p12 := prodP p11 p2
  let p13 := plus p10 p12
  let p14 := prodP p4 p13
  let p15 := prodP (pc (3*(k:Int)^2)) p5
  let p16 := prodP (pc (-4*(k:Int)^2)) p7
  let p17 := prodP p16 py
  let p18 := plus p15 p17
  let p19 := prodP (pc (12*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) p0
  let p20 := prodP p19 p2
  let p21 := plus p18 p20
  let p22 := prodP (pc (24*(w.center:Int)*(k:Int))) px
  let p23 := prodP p2 py
  let p24 := prodP p22 p23
  let p25 := plus p21 p24
  let p26 := sqP p2
  let p27 := prodP (pc (-36*(w.center:Int)^2)) p26
  let p28 := plus p25 p27
  let p29 := prodP (pc (-2*(k:Int))) p0
  let p30 := prodP (pc (8*(k:Int))) px
  let p31 := prodP p30 py
  let p32 := plus p29 p31
  let p33 := prodP (pc (12*(w.center:Int))) p2
  let p34 := plus p32 p33
  let p35 := prodP p28 p34
  let p36 := minus p14 p35
  let p37 := sqP p36
  let p38 := prodP (pc (-2)) p37
  let p39 := prodP (pc (-2)) p36
  let p40 := prodP (pc (0)) p2
  let p41 := prodP p28 p40
  let p42 := plus p1 p31
  let p43 := plus p42 p3
  let p44 := prodP p43 p13
  let p45 := minus p41 p44
  let p46 := prodP p39 p45
  let p47 := plus p38 p46
  let p48 := sqP p45
  let p49 := prodP (pc (0)) p48
  let p50 := plus p47 p49
  let p51 := plus p29 p3
  let p52 := prodP p51 p36
  let p53 := prodP (pc (4*(k:Int))) px
  let p54 := prodP p53 py
  let p55 := prodP p54 p45
  let p56 := plus p52 p55
  let p57 := prodP (pc (-(k:Int)^2)) p5
  let p58 := prodP (pc (4*(k:Int)^2)) p7
  let p59 := prodP p58 py
  let p60 := plus p57 p59
  let p61 := prodP (pc (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)) p0
  let p62 := prodP p61 p2
  let p63 := plus p60 p62
  let p64 := plus p63 p24
  let p65 := plus p64 p27
  let p66 := prodP p43 p34
  let p67 := prodP p4 p40
  let p68 := minus p66 p67
  let p69 := prodP p65 p68
  let p70 := plus p56 p69
  let p71 := prodP p70 p68
  let p72 := plus p50 p71
  p72

theorem projectT51010 (k : Nat) (w : Five) :
    Projected k w T5 ⟨true,false,true,false⟩ 12 (packetT51010 k w) := by
  intro x y X Y h
  simp [Position,sideH,rightH,topH,Ring65.delta,axis,evaluateFive,sq] at h
  obtain ⟨f0,f1,f2⟩ := h
  have h0 : (eT510100 k w x y).at3 X Y 1=0 := by
    simp [eT510100,Conic.at3] <;> grind
  have h1 : (eT510101 k w x y).at3 X Y 1=0 := by
    simp [eT510101,Line.at3] <;> grind
  have h2 : (eT510102 k w x y).at3 X Y 1=0 := by
    simp [eT510102,Line.at3] <;> grind
  have root := twoLines (by decide : (1:Int)≠0) h1 h2 h0
  have b0 := tq (tx x y)
  have b1 := tm (tc x y (2*(k:Int))) b0
  have b2 := tq (ty x y)
  have b3 := tm (tc x y (-12*(w.center:Int))) b2
  have b4 := ta b1 b3
  have b5 := tq b0
  have b6 := tm (tc x y (-4*(k:Int)^2)) b5
  have b7 := tm b0 (tx x y)
  have b8 := tm (tc x y (16*(k:Int)^2)) b7
  have b9 := tm b8 (ty x y)
  have b10 := ta b6 b9
  have b11 := tm (tc x y (-24*(w.bottom:Int)*(k:Int) + 24*(k:Int)*(w.top:Int))) b0
  have b12 := tm b11 b2
  have b13 := ta b10 b12
  have b14 := tm b4 b13
  have b15 := tm (tc x y (3*(k:Int)^2)) b5
  have b16 := tm (tc x y (-4*(k:Int)^2)) b7
  have b17 := tm b16 (ty x y)
  have b18 := ta b15 b17
  have b19 := tm (tc x y (12*(w.center:Int)*(k:Int) + 24*(w.bottom:Int)*(k:Int) - 12*(k:Int)^2 + 24*(k:Int)*(w.right:Int))) b0
  have b20 := tm b19 b2
  have b21 := ta b18 b20
  have b22 := tm (tc x y (24*(w.center:Int)*(k:Int))) (tx x y)
  have b23 := tm b2 (ty x y)
  have b24 := tm b22 b23
  have b25 := ta b21 b24
  have b26 := tq b2
  have b27 := tm (tc x y (-36*(w.center:Int)^2)) b26
  have b28 := ta b25 b27
  have b29 := tm (tc x y (-2*(k:Int))) b0
  have b30 := tm (tc x y (8*(k:Int))) (tx x y)
  have b31 := tm b30 (ty x y)
  have b32 := ta b29 b31
  have b33 := tm (tc x y (12*(w.center:Int))) b2
  have b34 := ta b32 b33
  have b35 := tm b28 b34
  have b36 := ts b14 b35
  have b37 := tq b36
  have b38 := tm (tc x y (-2)) b37
  have b39 := tm (tc x y (-2)) b36
  have b40 := tm (tc x y (0)) b2
  have b41 := tm b28 b40
  have b42 := ta b1 b31
  have b43 := ta b42 b3
  have b44 := tm b43 b13
  have b45 := ts b41 b44
  have b46 := tm b39 b45
  have b47 := ta b38 b46
  have b48 := tq b45
  have b49 := tm (tc x y (0)) b48
  have b50 := ta b47 b49
  have b51 := ta b29 b3
  have b52 := tm b51 b36
  have b53 := tm (tc x y (4*(k:Int))) (tx x y)
  have b54 := tm b53 (ty x y)
  have b55 := tm b54 b45
  have b56 := ta b52 b55
  have b57 := tm (tc x y (-(k:Int)^2)) b5
  have b58 := tm (tc x y (4*(k:Int)^2)) b7
  have b59 := tm b58 (ty x y)
  have b60 := ta b57 b59
  have b61 := tm (tc x y (-12*(w.center:Int)*(k:Int) - 24*(w.bottom:Int)*(k:Int) + 4*(k:Int)^2)) b0
  have b62 := tm b61 b2
  have b63 := ta b60 b62
  have b64 := ta b63 b24
  have b65 := ta b64 b27
  have b66 := tm b43 b34
  have b67 := tm b4 b40
  have b68 := ts b66 b67
  have b69 := tm b65 b68
  have b70 := ta b56 b69
  have b71 := tm b70 b68
  have b72 := ta b50 b71
  rw [← root]
  exact b72
#print axioms projectT51010

end Gate66
