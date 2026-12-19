import Plus.ContactScale
open Poly
namespace ContactOrder
open Normal
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

/-- Zero-based records 6 through 11 in Poly.candidates. -/
def batch1 : List Certificate := [
  ⟨⟨[⟨0,x,some 1,189⟩, ⟨0,y,some 7,112⟩, ⟨0,ny,none,112⟩, ⟨1,x,none,189⟩, ⟨1,y,some 2,42⟩, ⟨1,y,some 7,70⟩, ⟨1,ny,none,112⟩, ⟨2,x,none,63⟩, ⟨2,z,none,210⟩, ⟨3,x,some 2,105⟩, ⟨3,z,none,42⟩, ⟨3,y,none,108⟩, ⟨4,x,some 3,147⟩, ⟨4,y,none,144⟩, ⟨4,nx,none,147⟩, ⟨5,x,some 6,63⟩, ⟨5,x,some 8,168⟩, ⟨5,y,some 4,126⟩, ⟨5,nx,none,105⟩, ⟨5,nz,none,126⟩, ⟨6,x,some 0,189⟩, ⟨6,y,some 7,28⟩, ⟨6,y,some 8,126⟩, ⟨6,nz,none,126⟩, ⟨6,ny,none,28⟩, ⟨7,z,some 2,168⟩, ⟨7,y,some 3,42⟩, ⟨8,x,some 7,168⟩, ⟨8,y,some 3,108⟩, ⟨8,y,some 4,18⟩],
   [⟨0,nx,ny⟩, ⟨8,x,y⟩, ⟨7,y,z⟩, ⟨6,nx,nz⟩, ⟨5,y,nx⟩, ⟨4,nx,y⟩, ⟨3,x,z⟩, ⟨2,ny,x⟩, ⟨1,x,ny⟩]⟩,
  [(0,x,155), (0,z,-279), (3,nx,-2)]⟩,
  ⟨⟨[⟨0,x,none,126⟩, ⟨0,z,some 1,63⟩, ⟨0,y,some 7,154⟩, ⟨0,ny,none,28⟩, ⟨1,x,none,126⟩, ⟨1,z,none,105⟩, ⟨1,y,some 2,126⟩, ⟨2,z,none,147⟩, ⟨2,y,none,144⟩, ⟨3,z,some 2,147⟩, ⟨3,y,none,108⟩, ⟨3,nx,none,42⟩, ⟨4,x,some 8,168⟩, ⟨4,z,some 3,105⟩, ⟨4,nx,none,210⟩, ⟨4,nz,none,63⟩, ⟨5,z,some 6,189⟩, ⟨5,y,some 4,42⟩, ⟨5,y,some 8,70⟩, ⟨5,nz,none,189⟩, ⟨5,ny,none,112⟩, ⟨6,z,some 0,189⟩, ⟨6,y,some 7,56⟩, ⟨6,y,some 8,56⟩, ⟨6,ny,none,112⟩, ⟨7,z,some 1,168⟩, ⟨7,y,some 2,18⟩, ⟨7,y,some 3,24⟩, ⟨8,x,some 7,168⟩, ⟨8,y,some 3,126⟩],
   [⟨8,x,y⟩, ⟨7,y,z⟩, ⟨6,z,ny⟩, ⟨5,ny,nz⟩, ⟨4,nz,nx⟩, ⟨3,z,y⟩, ⟨2,y,z⟩, ⟨1,z,x⟩, ⟨0,x,ny⟩]⟩,
  [(0,z,41), (0,y,41), (0,nx,82), (2,nx,2)]⟩,
  ⟨⟨[⟨0,z,none,12⟩, ⟨0,y,some 1,25⟩, ⟨1,z,none,14⟩, ⟨1,y,none,15⟩, ⟨2,x,some 1,10⟩, ⟨2,x,some 8,10⟩, ⟨2,y,none,15⟩, ⟨2,nx,none,20⟩, ⟨3,z,some 8,14⟩, ⟨3,y,some 2,15⟩, ⟨3,nx,none,10⟩, ⟨3,nz,none,4⟩, ⟨4,z,some 8,12⟩, ⟨4,y,some 3,25⟩, ⟨4,nz,none,12⟩, ⟨5,x,some 6,10⟩, ⟨5,z,some 8,4⟩, ⟨5,y,some 4,25⟩, ⟨5,nz,none,14⟩, ⟨5,ny,none,15⟩, ⟨6,x,none,20⟩, ⟨6,y,some 7,15⟩, ⟨6,ny,none,15⟩, ⟨7,x,none,10⟩, ⟨7,z,none,4⟩, ⟨7,y,some 0,25⟩, ⟨8,x,some 6,10⟩, ⟨8,z,some 0,12⟩, ⟨8,z,some 1,4⟩, ⟨8,z,some 7,14⟩],
   [⟨0,nz,ny⟩, ⟨8,x,z⟩, ⟨7,ny,x⟩, ⟨6,x,ny⟩, ⟨5,ny,nz⟩, ⟨4,y,nz⟩, ⟨3,y,nx⟩, ⟨2,nx,y⟩, ⟨1,z,y⟩]⟩,
  [(0,x,-35), (0,z,30), (0,nx,1)]⟩,
  ⟨⟨[⟨0,x,none,182⟩, ⟨0,y,some 1,175⟩, ⟨0,y,some 6,150⟩, ⟨0,ny,none,195⟩, ⟨1,x,none,208⟩, ⟨1,z,none,130⟩, ⟨1,y,some 2,45⟩, ⟨2,z,none,260⟩, ⟨2,y,none,195⟩, ⟨3,x,some 7,52⟩, ⟨3,z,some 2,130⟩, ⟨3,y,none,195⟩, ⟨3,nx,none,182⟩, ⟨4,x,some 8,338⟩, ⟨4,y,some 3,175⟩, ⟨4,nx,none,208⟩, ⟨4,nz,none,130⟩, ⟨5,z,some 0,130⟩, ⟨5,z,some 7,130⟩, ⟨5,y,some 4,45⟩, ⟨5,y,some 8,150⟩, ⟨5,nz,none,260⟩, ⟨5,ny,none,195⟩, ⟨6,x,some 1,338⟩, ⟨6,y,some 2,150⟩, ⟨7,x,some 0,52⟩, ⟨7,x,some 6,338⟩, ⟨7,z,some 2,130⟩, ⟨8,x,some 7,338⟩, ⟨8,y,some 3,150⟩],
   [⟨8,x,y⟩, ⟨7,x,z⟩, ⟨6,y,x⟩, ⟨5,nz,ny⟩, ⟨4,y,nx⟩, ⟨3,z,y⟩, ⟨2,y,z⟩, ⟨1,ny,x⟩, ⟨0,x,ny⟩]⟩,
  [(0,x,-99), (0,z,198), (0,nx,-33), (1,nx,-2)]⟩,
  ⟨⟨[⟨0,x,some 7,130⟩, ⟨0,z,none,45⟩, ⟨0,y,some 1,338⟩, ⟨1,z,none,150⟩, ⟨1,y,none,338⟩, ⟨2,z,some 0,175⟩, ⟨2,z,some 1,150⟩, ⟨2,y,none,52⟩, ⟨2,nx,none,130⟩, ⟨3,x,some 4,130⟩, ⟨3,x,some 8,130⟩, ⟨3,z,some 2,195⟩, ⟨3,nx,none,260⟩, ⟨3,nz,none,195⟩, ⟨4,z,some 6,175⟩, ⟨4,y,some 8,208⟩, ⟨4,nz,none,45⟩, ⟨5,z,some 6,150⟩, ⟨5,y,some 4,338⟩, ⟨5,nz,none,150⟩, ⟨5,ny,none,338⟩, ⟨6,x,none,130⟩, ⟨6,z,some 7,195⟩, ⟨6,y,some 8,182⟩, ⟨6,ny,none,52⟩, ⟨7,x,none,260⟩, ⟨7,z,none,195⟩, ⟨8,x,some 7,130⟩, ⟨8,y,some 0,208⟩, ⟨8,y,some 2,182⟩],
   [⟨0,x,nz⟩, ⟨8,x,y⟩, ⟨7,z,x⟩, ⟨6,nz,x⟩, ⟨5,ny,nz⟩, ⟨4,nx,nz⟩, ⟨3,nz,nx⟩, ⟨2,z,y⟩, ⟨1,z,y⟩]⟩,
  [(0,x,-125), (0,y,100), (0,nx,2)]⟩,
  ⟨⟨[⟨0,x,some 7,130⟩, ⟨0,z,none,45⟩, ⟨0,y,some 1,338⟩, ⟨1,z,none,150⟩, ⟨1,y,none,338⟩, ⟨2,z,some 0,175⟩, ⟨2,z,some 1,150⟩, ⟨2,y,none,52⟩, ⟨2,nx,none,130⟩, ⟨3,x,some 4,130⟩, ⟨3,x,some 8,130⟩, ⟨3,z,some 2,195⟩, ⟨3,nx,none,260⟩, ⟨3,nz,none,195⟩, ⟨4,z,some 5,325⟩, ⟨4,y,some 8,52⟩, ⟨4,nz,none,195⟩, ⟨4,ny,none,182⟩, ⟨5,z,some 6,325⟩, ⟨5,y,some 8,156⟩, ⟨5,ny,none,156⟩, ⟨6,x,none,130⟩, ⟨6,z,some 7,195⟩, ⟨6,y,some 8,182⟩, ⟨6,ny,none,52⟩, ⟨7,x,none,260⟩, ⟨7,z,none,195⟩, ⟨8,x,some 7,130⟩, ⟨8,y,some 0,208⟩, ⟨8,y,some 2,182⟩],
   [⟨0,x,nz⟩, ⟨8,x,y⟩, ⟨7,z,x⟩, ⟨6,nz,x⟩, ⟨5,nz,ny⟩, ⟨4,nx,nz⟩, ⟨3,nz,nx⟩, ⟨2,z,y⟩, ⟨1,z,y⟩]⟩,
  [(0,x,-125), (0,y,100), (0,nx,2)]⟩]

theorem checked1 : checkRows ((candidates.drop 6).take 6) batch1=true := by decide +kernel
end ContactOrder
