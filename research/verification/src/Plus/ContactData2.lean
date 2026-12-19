import Plus.ContactScale
open Poly
namespace ContactOrder
open Normal
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

/-- Zero-based records 12 through 17 in Poly.candidates. -/
def batch2 : List Certificate := [
  ⟨⟨[⟨0,x,none,45⟩, ⟨0,z,some 1,338⟩, ⟨1,x,none,150⟩, ⟨1,z,none,338⟩, ⟨2,x,some 0,175⟩, ⟨2,x,some 1,150⟩, ⟨2,z,none,52⟩, ⟨2,y,none,130⟩, ⟨3,x,some 2,195⟩, ⟨3,y,none,260⟩, ⟨3,nx,none,195⟩, ⟨4,x,some 5,175⟩, ⟨4,x,some 8,150⟩, ⟨4,z,some 7,52⟩, ⟨4,y,some 3,130⟩, ⟨4,nx,none,195⟩, ⟨4,nz,none,182⟩, ⟨5,x,some 6,45⟩, ⟨5,z,some 8,338⟩, ⟨5,nz,none,208⟩, ⟨5,ny,none,130⟩, ⟨6,x,none,195⟩, ⟨6,y,some 0,130⟩, ⟨6,y,some 7,130⟩, ⟨6,ny,none,260⟩, ⟨7,z,some 0,208⟩, ⟨7,z,some 2,182⟩, ⟨7,y,some 3,130⟩, ⟨8,x,some 6,150⟩, ⟨8,z,some 7,338⟩],
   [⟨0,nx,nz⟩, ⟨8,x,z⟩, ⟨7,z,y⟩, ⟨6,x,ny⟩, ⟨5,nx,nz⟩, ⟨4,y,nx⟩, ⟨3,nx,y⟩, ⟨2,x,z⟩, ⟨1,x,z⟩]⟩,
  [(0,x,2475), (0,z,-4125), (0,y,132), (0,nz,1)]⟩,
  ⟨⟨[⟨0,x,none,52⟩, ⟨0,z,some 1,325⟩, ⟨0,ny,none,130⟩, ⟨1,x,none,156⟩, ⟨1,z,some 2,325⟩, ⟨2,x,none,182⟩, ⟨2,z,none,195⟩, ⟨2,y,some 3,130⟩, ⟨3,z,none,195⟩, ⟨3,y,none,260⟩, ⟨4,x,some 8,338⟩, ⟨4,z,some 3,45⟩, ⟨4,y,none,130⟩, ⟨4,nx,none,208⟩, ⟨5,x,some 7,52⟩, ⟨5,z,some 4,175⟩, ⟨5,z,some 8,150⟩, ⟨5,nx,none,182⟩, ⟨5,nz,none,195⟩, ⟨6,z,some 0,195⟩, ⟨6,y,some 5,130⟩, ⟨6,y,some 7,130⟩, ⟨6,nz,none,195⟩, ⟨6,ny,none,260⟩, ⟨7,x,some 0,182⟩, ⟨7,x,some 1,156⟩, ⟨7,x,some 2,52⟩, ⟨7,y,some 3,130⟩, ⟨8,x,some 7,338⟩, ⟨8,z,some 3,150⟩],
   [⟨8,x,z⟩, ⟨7,x,y⟩, ⟨6,nz,ny⟩, ⟨5,nz,nx⟩, ⟨4,z,y⟩, ⟨3,y,z⟩, ⟨2,z,x⟩, ⟨1,nz,x⟩, ⟨0,x,ny⟩]⟩,
  [(0,x,-33), (0,z,231), (0,y,-33), (4,x,-2)]⟩,
  ⟨⟨[⟨0,x,none,252⟩, ⟨0,z,some 1,126⟩, ⟨0,y,some 7,119⟩, ⟨0,ny,none,245⟩, ⟨1,x,none,252⟩, ⟨1,z,none,210⟩, ⟨1,y,some 2,252⟩, ⟨2,z,none,294⟩, ⟨2,y,none,141⟩, ⟨3,x,some 2,294⟩, ⟨3,y,none,363⟩, ⟨3,nx,none,84⟩, ⟨4,x,some 8,336⟩, ⟨4,z,some 3,210⟩, ⟨4,nx,none,420⟩, ⟨4,nz,none,126⟩, ⟨5,x,some 6,378⟩, ⟨5,y,some 4,84⟩, ⟨5,y,some 8,329⟩, ⟨5,nz,none,378⟩, ⟨5,ny,none,35⟩, ⟨6,x,some 0,378⟩, ⟨6,y,some 7,133⟩, ⟨6,y,some 8,91⟩, ⟨6,ny,none,224⟩, ⟨7,z,some 1,336⟩, ⟨7,y,some 2,183⟩, ⟨7,y,some 3,69⟩, ⟨8,z,some 7,336⟩, ⟨8,y,some 3,84⟩],
   [⟨8,nx,y⟩, ⟨7,y,z⟩, ⟨6,x,ny⟩, ⟨5,ny,nz⟩, ⟨4,nz,nx⟩, ⟨3,nx,y⟩, ⟨2,y,z⟩, ⟨1,z,x⟩, ⟨0,x,ny⟩]⟩,
  [(0,z,40), (0,y,40), (0,nx,20), (2,nx,1)]⟩,
  ⟨⟨[⟨0,x,none,252⟩, ⟨0,z,some 1,126⟩, ⟨0,y,some 7,119⟩, ⟨0,ny,none,245⟩, ⟨1,x,none,252⟩, ⟨1,z,none,210⟩, ⟨1,y,some 2,252⟩, ⟨2,z,none,294⟩, ⟨2,y,none,141⟩, ⟨3,x,some 2,294⟩, ⟨3,y,none,363⟩, ⟨3,nx,none,84⟩, ⟨4,x,some 8,336⟩, ⟨4,z,some 3,210⟩, ⟨4,nx,none,420⟩, ⟨4,nz,none,126⟩, ⟨5,z,some 6,378⟩, ⟨5,y,some 4,84⟩, ⟨5,y,some 8,140⟩, ⟨5,nz,none,378⟩, ⟨5,ny,none,224⟩, ⟨6,x,some 0,378⟩, ⟨6,y,some 7,133⟩, ⟨6,y,some 8,280⟩, ⟨6,ny,none,35⟩, ⟨7,z,some 1,336⟩, ⟨7,y,some 2,183⟩, ⟨7,y,some 3,69⟩, ⟨8,z,some 7,336⟩, ⟨8,y,some 3,84⟩],
   [⟨8,nx,y⟩, ⟨7,y,z⟩, ⟨6,nz,x⟩, ⟨5,ny,nz⟩, ⟨4,nz,nx⟩, ⟨3,nx,y⟩, ⟨2,y,z⟩, ⟨1,z,x⟩, ⟨0,x,ny⟩]⟩,
  [(0,z,40), (0,y,40), (0,nx,20), (2,nx,1)]⟩,
  ⟨⟨[⟨0,x,none,252⟩, ⟨0,z,some 1,126⟩, ⟨0,y,some 7,119⟩, ⟨0,ny,none,245⟩, ⟨1,x,none,252⟩, ⟨1,z,none,210⟩, ⟨1,y,some 2,252⟩, ⟨2,z,none,294⟩, ⟨2,y,none,288⟩, ⟨3,z,some 2,294⟩, ⟨3,y,none,216⟩, ⟨3,nx,none,84⟩, ⟨4,x,some 8,336⟩, ⟨4,z,some 3,210⟩, ⟨4,nx,none,420⟩, ⟨4,nz,none,126⟩, ⟨5,x,some 6,378⟩, ⟨5,y,some 4,84⟩, ⟨5,y,some 7,77⟩, ⟨5,y,some 8,252⟩, ⟨5,nz,none,378⟩, ⟨5,ny,none,35⟩, ⟨6,x,some 0,378⟩, ⟨6,y,some 7,224⟩, ⟨6,ny,none,224⟩, ⟨7,z,some 1,336⟩, ⟨7,y,some 2,36⟩, ⟨7,y,some 3,48⟩, ⟨8,x,some 7,336⟩, ⟨8,y,some 3,252⟩],
   [⟨8,x,y⟩, ⟨7,y,z⟩, ⟨6,x,ny⟩, ⟨5,ny,nz⟩, ⟨4,nz,nx⟩, ⟨3,z,y⟩, ⟨2,y,z⟩, ⟨1,z,x⟩, ⟨0,x,ny⟩]⟩,
  [(0,z,82), (0,y,82), (0,nx,41), (2,nx,1)]⟩,
  ⟨⟨[⟨0,x,none,252⟩, ⟨0,z,some 1,126⟩, ⟨0,y,some 7,119⟩, ⟨0,ny,none,245⟩, ⟨1,x,none,252⟩, ⟨1,z,none,210⟩, ⟨1,y,some 2,252⟩, ⟨2,z,none,294⟩, ⟨2,y,none,288⟩, ⟨3,z,some 2,294⟩, ⟨3,y,none,216⟩, ⟨3,nx,none,84⟩, ⟨4,x,some 8,336⟩, ⟨4,z,some 3,210⟩, ⟨4,nx,none,420⟩, ⟨4,nz,none,126⟩, ⟨5,x,some 6,378⟩, ⟨5,y,some 4,84⟩, ⟨5,y,some 8,329⟩, ⟨5,nz,none,378⟩, ⟨5,ny,none,35⟩, ⟨6,x,some 0,378⟩, ⟨6,y,some 7,133⟩, ⟨6,y,some 8,91⟩, ⟨6,ny,none,224⟩, ⟨7,z,some 1,336⟩, ⟨7,y,some 2,36⟩, ⟨7,y,some 3,216⟩, ⟨8,z,some 7,336⟩, ⟨8,y,some 3,84⟩],
   [⟨8,nx,y⟩, ⟨7,y,z⟩, ⟨6,x,ny⟩, ⟨5,ny,nz⟩, ⟨4,nz,nx⟩, ⟨3,z,y⟩, ⟨2,y,z⟩, ⟨1,z,x⟩, ⟨0,x,ny⟩]⟩,
  [(0,z,82), (0,y,82), (0,nx,41), (2,nx,1)]⟩]

theorem checked2 : checkRows ((candidates.drop 12).take 6) batch2=true := by decide +kernel
end ContactOrder
