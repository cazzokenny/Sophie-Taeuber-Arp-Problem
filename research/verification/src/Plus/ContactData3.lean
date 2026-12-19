import Plus.ContactScale
open Poly
namespace ContactOrder
open Normal
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

/-- Zero-based records 18 through 23 in Poly.candidates. -/
def batch3 : List Certificate := [
  ⟨⟨[⟨0,x,none,252⟩, ⟨0,z,some 1,126⟩, ⟨0,y,some 7,119⟩, ⟨0,ny,none,245⟩, ⟨1,x,none,252⟩, ⟨1,z,none,210⟩, ⟨1,y,some 2,252⟩, ⟨2,z,none,294⟩, ⟨2,y,none,288⟩, ⟨3,z,some 2,294⟩, ⟨3,y,none,216⟩, ⟨3,nx,none,84⟩, ⟨4,x,some 8,336⟩, ⟨4,z,some 3,210⟩, ⟨4,nx,none,420⟩, ⟨4,nz,none,126⟩, ⟨5,z,some 6,378⟩, ⟨5,y,some 4,84⟩, ⟨5,y,some 8,140⟩, ⟨5,nz,none,378⟩, ⟨5,ny,none,224⟩, ⟨6,x,some 0,378⟩, ⟨6,y,some 7,301⟩, ⟨6,y,some 8,112⟩, ⟨6,ny,none,35⟩, ⟨7,z,some 1,336⟩, ⟨7,y,some 2,36⟩, ⟨7,y,some 3,48⟩, ⟨8,x,some 7,336⟩, ⟨8,y,some 3,252⟩],
   [⟨8,x,y⟩, ⟨7,y,z⟩, ⟨6,nz,x⟩, ⟨5,ny,nz⟩, ⟨4,nz,nx⟩, ⟨3,z,y⟩, ⟨2,y,z⟩, ⟨1,z,x⟩, ⟨0,x,ny⟩]⟩,
  [(0,z,82), (0,y,82), (0,nx,41), (2,nx,1)]⟩,
  ⟨⟨[⟨0,x,none,252⟩, ⟨0,z,some 1,126⟩, ⟨0,y,some 7,119⟩, ⟨0,ny,none,245⟩, ⟨1,x,none,252⟩, ⟨1,z,none,210⟩, ⟨1,y,some 2,252⟩, ⟨2,z,none,294⟩, ⟨2,y,none,288⟩, ⟨3,z,some 2,294⟩, ⟨3,y,none,216⟩, ⟨3,nx,none,84⟩, ⟨4,x,some 8,336⟩, ⟨4,z,some 3,210⟩, ⟨4,nx,none,420⟩, ⟨4,nz,none,126⟩, ⟨5,z,some 6,378⟩, ⟨5,y,some 4,84⟩, ⟨5,y,some 8,140⟩, ⟨5,nz,none,378⟩, ⟨5,ny,none,224⟩, ⟨6,x,some 0,378⟩, ⟨6,y,some 7,133⟩, ⟨6,y,some 8,280⟩, ⟨6,ny,none,35⟩, ⟨7,z,some 1,336⟩, ⟨7,y,some 2,36⟩, ⟨7,y,some 3,216⟩, ⟨8,z,some 7,336⟩, ⟨8,y,some 3,84⟩],
   [⟨8,nx,y⟩, ⟨7,y,z⟩, ⟨6,nz,x⟩, ⟨5,ny,nz⟩, ⟨4,nz,nx⟩, ⟨3,z,y⟩, ⟨2,y,z⟩, ⟨1,z,x⟩, ⟨0,x,ny⟩]⟩,
  [(0,z,82), (0,y,82), (0,nx,41), (2,nx,1)]⟩,
  ⟨⟨[⟨0,x,some 1,378⟩, ⟨0,y,some 7,224⟩, ⟨0,ny,none,224⟩, ⟨1,x,none,252⟩, ⟨1,z,some 2,126⟩, ⟨1,y,some 7,119⟩, ⟨1,ny,none,245⟩, ⟨2,x,none,252⟩, ⟨2,z,none,210⟩, ⟨2,y,some 3,252⟩, ⟨3,z,none,294⟩, ⟨3,y,none,141⟩, ⟨4,x,some 3,294⟩, ⟨4,y,none,363⟩, ⟨4,nx,none,84⟩, ⟨5,x,some 8,336⟩, ⟨5,z,some 4,210⟩, ⟨5,nx,none,420⟩, ⟨5,nz,none,126⟩, ⟨6,x,some 0,378⟩, ⟨6,y,some 5,84⟩, ⟨6,y,some 7,77⟩, ⟨6,y,some 8,252⟩, ⟨6,nz,none,378⟩, ⟨6,ny,none,35⟩, ⟨7,z,some 2,336⟩, ⟨7,y,some 3,84⟩, ⟨8,x,some 7,336⟩, ⟨8,y,some 3,99⟩, ⟨8,y,some 4,153⟩],
   [⟨0,nx,ny⟩, ⟨8,x,y⟩, ⟨7,y,z⟩, ⟨6,ny,nz⟩, ⟨5,nz,nx⟩, ⟨4,nx,y⟩, ⟨3,y,z⟩, ⟨2,z,x⟩, ⟨1,x,ny⟩]⟩,
  [(0,x,20), (0,z,-40), (3,nx,1)]⟩,
  ⟨⟨[⟨0,z,some 1,378⟩, ⟨0,y,some 7,35⟩, ⟨0,ny,none,413⟩, ⟨1,x,none,252⟩, ⟨1,z,some 2,126⟩, ⟨1,y,some 7,308⟩, ⟨1,ny,none,56⟩, ⟨2,x,none,252⟩, ⟨2,z,none,210⟩, ⟨2,y,some 3,252⟩, ⟨3,z,none,294⟩, ⟨3,y,none,141⟩, ⟨4,x,some 3,294⟩, ⟨4,y,none,363⟩, ⟨4,nx,none,84⟩, ⟨5,x,some 8,336⟩, ⟨5,z,some 4,210⟩, ⟨5,nx,none,420⟩, ⟨5,nz,none,126⟩, ⟨6,x,some 0,378⟩, ⟨6,y,some 5,84⟩, ⟨6,y,some 7,77⟩, ⟨6,y,some 8,252⟩, ⟨6,nz,none,378⟩, ⟨6,ny,none,35⟩, ⟨7,z,some 2,336⟩, ⟨7,y,some 3,84⟩, ⟨8,x,some 7,336⟩, ⟨8,y,some 3,99⟩, ⟨8,y,some 4,153⟩],
   [⟨0,z,ny⟩, ⟨8,x,y⟩, ⟨7,y,z⟩, ⟨6,ny,nz⟩, ⟨5,nz,nx⟩, ⟨4,nx,y⟩, ⟨3,y,z⟩, ⟨2,z,x⟩, ⟨1,x,ny⟩]⟩,
  [(0,z,-120), (0,y,60), (0,nx,-20), (3,nx,1)]⟩,
  ⟨⟨[⟨0,x,some 1,378⟩, ⟨0,y,some 7,224⟩, ⟨0,ny,none,224⟩, ⟨1,x,none,378⟩, ⟨1,y,some 2,84⟩, ⟨1,y,some 7,140⟩, ⟨1,ny,none,224⟩, ⟨2,x,none,126⟩, ⟨2,z,none,420⟩, ⟨3,x,some 2,210⟩, ⟨3,z,none,84⟩, ⟨3,y,none,363⟩, ⟨4,z,some 3,294⟩, ⟨4,y,none,141⟩, ⟨4,nx,none,294⟩, ⟨5,x,some 6,126⟩, ⟨5,x,some 8,336⟩, ⟨5,y,some 4,252⟩, ⟨5,nx,none,210⟩, ⟨5,nz,none,252⟩, ⟨6,x,some 0,378⟩, ⟨6,y,some 7,56⟩, ⟨6,y,some 8,252⟩, ⟨6,nz,none,252⟩, ⟨6,ny,none,56⟩, ⟨7,z,some 2,336⟩, ⟨7,y,some 3,84⟩, ⟨8,x,some 7,336⟩, ⟨8,y,some 3,69⟩, ⟨8,y,some 4,183⟩],
   [⟨0,nx,ny⟩, ⟨8,x,y⟩, ⟨7,y,z⟩, ⟨6,nx,nz⟩, ⟨5,y,nx⟩, ⟨4,z,y⟩, ⟨3,x,z⟩, ⟨2,ny,x⟩, ⟨1,x,ny⟩]⟩,
  [(0,x,130), (0,z,-234), (3,nx,-1)]⟩,
  ⟨⟨[⟨0,z,some 1,378⟩, ⟨0,y,some 7,35⟩, ⟨0,ny,none,413⟩, ⟨1,x,none,378⟩, ⟨1,y,some 2,84⟩, ⟨1,y,some 7,329⟩, ⟨1,ny,none,35⟩, ⟨2,x,none,126⟩, ⟨2,z,none,420⟩, ⟨3,x,some 2,210⟩, ⟨3,z,none,84⟩, ⟨3,y,none,216⟩, ⟨4,x,some 3,294⟩, ⟨4,y,none,288⟩, ⟨4,nx,none,294⟩, ⟨5,x,some 6,126⟩, ⟨5,x,some 8,336⟩, ⟨5,y,some 4,252⟩, ⟨5,nx,none,210⟩, ⟨5,nz,none,252⟩, ⟨6,x,some 0,378⟩, ⟨6,y,some 7,56⟩, ⟨6,y,some 8,252⟩, ⟨6,nz,none,252⟩, ⟨6,ny,none,56⟩, ⟨7,z,some 2,336⟩, ⟨7,y,some 3,84⟩, ⟨8,x,some 7,336⟩, ⟨8,y,some 3,216⟩, ⟨8,y,some 4,36⟩],
   [⟨0,z,ny⟩, ⟨8,x,y⟩, ⟨7,y,z⟩, ⟨6,nx,nz⟩, ⟨5,y,nx⟩, ⟨4,nx,y⟩, ⟨3,x,z⟩, ⟨2,ny,x⟩, ⟨1,x,ny⟩]⟩,
  [(0,x,-62), (0,z,-837), (3,nx,-1)]⟩]

theorem checked3 : checkRows ((candidates.drop 18).take 6) batch3=true := by decide +kernel
end ContactOrder
