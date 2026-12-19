import Plus.ContactScale
open Poly
namespace ContactOrder
open Normal
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

/-- Zero-based records 0 through 5 in Poly.candidates. -/
def batch0 : List Certificate := [
  ⟨⟨[⟨0,x,some 1,6⟩, ⟨0,x,some 2,6⟩, ⟨0,y,some 7,4⟩, ⟨0,ny,none,4⟩, ⟨1,x,none,6⟩, ⟨1,y,some 2,8⟩, ⟨1,ny,none,8⟩, ⟨2,x,none,6⟩, ⟨2,y,some 3,4⟩, ⟨2,y,some 7,4⟩, ⟨3,z,none,12⟩, ⟨3,y,none,4⟩, ⟨4,x,some 7,3⟩, ⟨4,z,some 3,2⟩, ⟨4,y,none,8⟩, ⟨4,nx,none,5⟩, ⟨5,x,some 7,5⟩, ⟨5,y,some 4,10⟩, ⟨5,nx,none,3⟩, ⟨6,x,some 0,4⟩, ⟨6,z,some 5,2⟩, ⟨6,z,some 8,10⟩, ⟨6,nx,none,4⟩, ⟨6,nz,none,12⟩, ⟨7,z,some 3,10⟩, ⟨8,x,some 0,8⟩, ⟨8,z,some 7,2⟩, ⟨8,y,some 5,8⟩],
   [⟨0,nx,ny⟩, ⟨8,z,y⟩, ⟨7,ny,nx⟩, ⟨6,nz,nx⟩, ⟨5,y,nx⟩, ⟨4,z,y⟩, ⟨3,y,z⟩, ⟨2,ny,x⟩, ⟨1,x,ny⟩]⟩,
  [(0,x,2), (1,z,-2), (4,nz,1)]⟩,
  ⟨⟨[⟨0,x,some 1,6⟩, ⟨0,x,some 2,6⟩, ⟨0,y,some 7,4⟩, ⟨0,ny,none,4⟩, ⟨1,x,none,6⟩, ⟨1,y,some 2,8⟩, ⟨1,ny,none,8⟩, ⟨2,x,none,6⟩, ⟨2,y,some 3,4⟩, ⟨2,y,some 7,4⟩, ⟨3,z,none,12⟩, ⟨3,y,none,4⟩, ⟨4,x,some 7,8⟩, ⟨4,z,some 3,2⟩, ⟨4,y,none,3⟩, ⟨5,x,some 4,10⟩, ⟨5,y,none,5⟩, ⟨5,nx,none,8⟩, ⟨6,x,some 0,4⟩, ⟨6,z,some 5,2⟩, ⟨6,z,some 8,10⟩, ⟨6,nx,none,4⟩, ⟨6,nz,none,12⟩, ⟨7,z,some 3,10⟩, ⟨8,x,some 0,8⟩, ⟨8,z,some 7,2⟩, ⟨8,y,some 4,5⟩, ⟨8,y,some 5,3⟩],
   [⟨0,nx,ny⟩, ⟨8,z,y⟩, ⟨7,ny,nx⟩, ⟨6,nz,nx⟩, ⟨5,nx,y⟩, ⟨4,z,y⟩, ⟨3,y,z⟩, ⟨2,ny,x⟩, ⟨1,x,ny⟩]⟩,
  [(0,x,3), (1,z,-3), (4,nx,1)]⟩,
  ⟨⟨[⟨0,x,some 1,10⟩, ⟨0,x,some 2,2⟩, ⟨0,y,some 7,4⟩, ⟨0,ny,none,4⟩, ⟨1,x,none,2⟩, ⟨1,z,some 2,8⟩, ⟨1,ny,none,8⟩, ⟨2,x,none,10⟩, ⟨2,y,some 3,4⟩, ⟨2,y,some 7,4⟩, ⟨3,z,none,12⟩, ⟨3,y,none,4⟩, ⟨4,x,some 7,3⟩, ⟨4,z,some 3,2⟩, ⟨4,y,none,8⟩, ⟨4,nx,none,5⟩, ⟨5,x,some 7,5⟩, ⟨5,y,some 4,10⟩, ⟨5,nx,none,3⟩, ⟨6,x,some 0,4⟩, ⟨6,z,some 5,2⟩, ⟨6,z,some 8,10⟩, ⟨6,nx,none,4⟩, ⟨6,nz,none,12⟩, ⟨7,z,some 3,10⟩, ⟨8,x,some 0,8⟩, ⟨8,z,some 7,2⟩, ⟨8,y,some 5,8⟩],
   [⟨0,nx,ny⟩, ⟨8,z,y⟩, ⟨7,ny,nx⟩, ⟨6,nz,nx⟩, ⟨5,y,nx⟩, ⟨4,z,y⟩, ⟨3,y,z⟩, ⟨2,nz,x⟩, ⟨1,x,ny⟩]⟩,
  [(1,z,-2), (4,nz,1)]⟩,
  ⟨⟨[⟨0,x,some 1,10⟩, ⟨0,x,some 2,2⟩, ⟨0,y,some 7,4⟩, ⟨0,ny,none,4⟩, ⟨1,x,none,2⟩, ⟨1,z,some 2,8⟩, ⟨1,ny,none,8⟩, ⟨2,x,none,10⟩, ⟨2,y,some 3,4⟩, ⟨2,y,some 7,4⟩, ⟨3,z,none,12⟩, ⟨3,y,none,4⟩, ⟨4,x,some 7,8⟩, ⟨4,z,some 3,2⟩, ⟨4,y,none,3⟩, ⟨5,x,some 4,10⟩, ⟨5,y,none,5⟩, ⟨5,nx,none,8⟩, ⟨6,x,some 0,4⟩, ⟨6,z,some 5,2⟩, ⟨6,z,some 8,10⟩, ⟨6,nx,none,4⟩, ⟨6,nz,none,12⟩, ⟨7,z,some 3,10⟩, ⟨8,x,some 0,8⟩, ⟨8,z,some 7,2⟩, ⟨8,y,some 4,5⟩, ⟨8,y,some 5,3⟩],
   [⟨0,nx,ny⟩, ⟨8,z,y⟩, ⟨7,ny,nx⟩, ⟨6,nz,nx⟩, ⟨5,nx,y⟩, ⟨4,z,y⟩, ⟨3,y,z⟩, ⟨2,nz,x⟩, ⟨1,x,ny⟩]⟩,
  [(1,z,-3), (4,nx,1)]⟩,
  ⟨⟨[⟨0,z,some 2,72⟩, ⟨0,y,some 6,126⟩, ⟨0,y,some 7,126⟩, ⟨0,y,some 8,42⟩, ⟨0,nz,none,72⟩, ⟨1,x,none,42⟩, ⟨1,z,some 2,33⟩, ⟨1,y,some 0,294⟩, ⟨1,nz,none,75⟩, ⟨1,ny,none,252⟩, ⟨2,x,none,210⟩, ⟨2,z,none,63⟩, ⟨2,y,some 3,42⟩, ⟨3,z,none,189⟩, ⟨3,y,none,112⟩, ⟨4,z,some 3,189⟩, ⟨4,y,none,112⟩, ⟨5,z,some 4,189⟩, ⟨5,y,none,28⟩, ⟨5,nx,none,126⟩, ⟨6,z,some 5,63⟩, ⟨6,z,some 8,168⟩, ⟨6,nx,none,126⟩, ⟨6,nz,none,105⟩, ⟨7,x,some 2,168⟩, ⟨7,y,some 3,70⟩, ⟨7,y,some 4,56⟩, ⟨8,x,some 7,168⟩, ⟨8,y,some 4,56⟩, ⟨8,y,some 5,154⟩],
   [⟨0,nz,ny⟩, ⟨8,nz,x⟩, ⟨7,x,y⟩, ⟨6,nz,nx⟩, ⟨5,z,y⟩, ⟨4,z,y⟩, ⟨3,y,z⟩, ⟨2,z,x⟩, ⟨1,x,nz⟩]⟩,
  [(0,x,-185), (0,z,962), (3,nx,1)]⟩,
  ⟨⟨[⟨0,z,some 2,72⟩, ⟨0,y,some 6,126⟩, ⟨0,y,some 7,42⟩, ⟨0,y,some 8,126⟩, ⟨0,nz,none,72⟩, ⟨1,x,none,42⟩, ⟨1,z,some 2,33⟩, ⟨1,y,some 0,294⟩, ⟨1,nz,none,75⟩, ⟨1,ny,none,252⟩, ⟨2,x,none,210⟩, ⟨2,z,none,63⟩, ⟨2,y,some 3,42⟩, ⟨3,z,none,189⟩, ⟨3,y,none,112⟩, ⟨4,z,some 3,189⟩, ⟨4,y,none,112⟩, ⟨5,z,some 4,189⟩, ⟨5,y,none,28⟩, ⟨5,nx,none,126⟩, ⟨6,z,some 5,63⟩, ⟨6,z,some 8,168⟩, ⟨6,nx,none,126⟩, ⟨6,nz,none,105⟩, ⟨7,x,some 2,168⟩, ⟨7,y,some 3,70⟩, ⟨7,y,some 4,112⟩, ⟨7,y,some 5,28⟩, ⟨8,z,some 7,168⟩, ⟨8,y,some 5,126⟩],
   [⟨0,nz,ny⟩, ⟨8,z,y⟩, ⟨7,x,y⟩, ⟨6,nz,nx⟩, ⟨5,z,y⟩, ⟨4,z,y⟩, ⟨3,y,z⟩, ⟨2,z,x⟩, ⟨1,x,nz⟩]⟩,
  [(0,x,-185), (0,z,962), (3,nx,1)]⟩]

theorem checked0 : checkRows ((candidates.drop 0).take 6) batch0=true := by decide +kernel
end ContactOrder
