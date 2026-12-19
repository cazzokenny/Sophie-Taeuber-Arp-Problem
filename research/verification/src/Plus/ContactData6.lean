import Plus.ContactScale
open Poly
namespace ContactOrder
open Normal
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

/-- Zero-based records 36 through 41 in Poly.candidates. -/
def batch6 : List Certificate := [
  ⟨⟨[⟨0,z,some 2,144⟩, ⟨0,y,some 6,252⟩, ⟨0,y,some 7,252⟩, ⟨0,y,some 8,84⟩, ⟨0,nz,none,144⟩, ⟨1,x,none,84⟩, ⟨1,z,some 2,66⟩, ⟨1,y,some 0,588⟩, ⟨1,nz,none,150⟩, ⟨1,ny,none,504⟩, ⟨2,x,none,420⟩, ⟨2,z,none,126⟩, ⟨2,y,some 3,84⟩, ⟨3,z,none,378⟩, ⟨3,y,none,35⟩, ⟨4,x,some 3,378⟩, ⟨4,y,none,413⟩, ⟨5,z,some 4,378⟩, ⟨5,y,none,56⟩, ⟨5,nx,none,252⟩, ⟨6,z,some 5,126⟩, ⟨6,z,some 8,336⟩, ⟨6,nx,none,252⟩, ⟨6,nz,none,210⟩, ⟨7,x,some 2,336⟩, ⟨7,y,some 3,252⟩, ⟨8,x,some 7,336⟩, ⟨8,y,some 3,77⟩, ⟨8,y,some 4,35⟩, ⟨8,y,some 5,308⟩],
   [⟨0,nz,ny⟩, ⟨8,nz,x⟩, ⟨7,x,y⟩, ⟨6,nz,nx⟩, ⟨5,z,y⟩, ⟨4,x,y⟩, ⟨3,y,z⟩, ⟨2,z,x⟩, ⟨1,x,nz⟩]⟩,
  [(0,x,30), (0,z,-156), (3,nx,-1)]⟩,
  ⟨⟨[⟨0,z,some 2,144⟩, ⟨0,y,some 6,252⟩, ⟨0,y,some 7,84⟩, ⟨0,y,some 8,252⟩, ⟨0,nz,none,144⟩, ⟨1,x,none,84⟩, ⟨1,z,some 2,66⟩, ⟨1,y,some 0,588⟩, ⟨1,nz,none,150⟩, ⟨1,ny,none,504⟩, ⟨2,x,none,420⟩, ⟨2,z,none,126⟩, ⟨2,y,some 3,84⟩, ⟨3,z,none,378⟩, ⟨3,y,none,35⟩, ⟨4,x,some 3,378⟩, ⟨4,y,none,413⟩, ⟨5,z,some 4,378⟩, ⟨5,y,none,56⟩, ⟨5,nx,none,252⟩, ⟨6,z,some 5,126⟩, ⟨6,z,some 8,336⟩, ⟨6,nx,none,252⟩, ⟨6,nz,none,210⟩, ⟨7,x,some 2,336⟩, ⟨7,y,some 3,329⟩, ⟨7,y,some 4,35⟩, ⟨7,y,some 5,56⟩, ⟨8,z,some 7,336⟩, ⟨8,y,some 5,252⟩],
   [⟨0,nz,ny⟩, ⟨8,z,y⟩, ⟨7,x,y⟩, ⟨6,nz,nx⟩, ⟨5,z,y⟩, ⟨4,x,y⟩, ⟨3,y,z⟩, ⟨2,z,x⟩, ⟨1,x,nz⟩]⟩,
  [(0,x,30), (0,z,-156), (3,nx,-1)]⟩,
  ⟨⟨[⟨0,z,some 2,144⟩, ⟨0,y,some 6,252⟩, ⟨0,y,some 7,252⟩, ⟨0,y,some 8,84⟩, ⟨0,nz,none,144⟩, ⟨1,x,none,84⟩, ⟨1,z,some 2,66⟩, ⟨1,y,some 0,588⟩, ⟨1,nz,none,150⟩, ⟨1,ny,none,504⟩, ⟨2,x,none,420⟩, ⟨2,z,none,126⟩, ⟨2,y,some 3,84⟩, ⟨3,z,none,378⟩, ⟨3,y,none,224⟩, ⟨4,z,some 3,378⟩, ⟨4,y,none,35⟩, ⟨5,x,some 4,378⟩, ⟨5,y,none,245⟩, ⟨5,nx,none,252⟩, ⟨6,z,some 5,126⟩, ⟨6,z,some 8,336⟩, ⟨6,nx,none,252⟩, ⟨6,nz,none,210⟩, ⟨7,x,some 2,336⟩, ⟨7,y,some 3,140⟩, ⟨7,y,some 4,112⟩, ⟨8,x,some 7,336⟩, ⟨8,y,some 4,301⟩, ⟨8,y,some 5,119⟩],
   [⟨0,nz,ny⟩, ⟨8,nz,x⟩, ⟨7,x,y⟩, ⟨6,nz,nx⟩, ⟨5,nx,y⟩, ⟨4,z,y⟩, ⟨3,y,z⟩, ⟨2,z,x⟩, ⟨1,x,nz⟩]⟩,
  [(0,x,23865), (0,z,-124098), (3,nx,-129), (4,nx,1)]⟩,
  ⟨⟨[⟨0,z,some 2,144⟩, ⟨0,y,some 6,252⟩, ⟨0,y,some 7,84⟩, ⟨0,y,some 8,252⟩, ⟨0,nz,none,144⟩, ⟨1,x,none,84⟩, ⟨1,z,some 2,66⟩, ⟨1,y,some 0,588⟩, ⟨1,nz,none,150⟩, ⟨1,ny,none,504⟩, ⟨2,x,none,420⟩, ⟨2,z,none,126⟩, ⟨2,y,some 3,84⟩, ⟨3,z,none,378⟩, ⟨3,y,none,224⟩, ⟨4,z,some 3,378⟩, ⟨4,y,none,35⟩, ⟨5,x,some 4,378⟩, ⟨5,y,none,245⟩, ⟨5,nx,none,252⟩, ⟨6,z,some 5,126⟩, ⟨6,z,some 8,336⟩, ⟨6,nx,none,252⟩, ⟨6,nz,none,210⟩, ⟨7,x,some 2,336⟩, ⟨7,y,some 3,140⟩, ⟨7,y,some 4,280⟩, ⟨8,z,some 7,336⟩, ⟨8,y,some 4,133⟩, ⟨8,y,some 5,119⟩],
   [⟨0,nz,ny⟩, ⟨8,z,y⟩, ⟨7,x,y⟩, ⟨6,nz,nx⟩, ⟨5,nx,y⟩, ⟨4,z,y⟩, ⟨3,y,z⟩, ⟨2,z,x⟩, ⟨1,x,nz⟩]⟩,
  [(0,x,23865), (0,z,-124098), (3,nx,-129), (4,nx,1)]⟩,
  ⟨⟨[⟨0,z,none,24⟩, ⟨0,y,some 1,50⟩, ⟨1,z,none,33⟩, ⟨1,y,none,20⟩, ⟨2,x,some 1,30⟩, ⟨2,y,none,40⟩, ⟨2,nx,none,30⟩, ⟨3,z,some 8,33⟩, ⟨3,y,some 2,20⟩, ⟨3,nx,none,30⟩, ⟨3,nz,none,3⟩, ⟨4,z,some 8,24⟩, ⟨4,y,some 3,50⟩, ⟨4,nz,none,24⟩, ⟨5,x,some 6,30⟩, ⟨5,z,some 8,3⟩, ⟨5,y,some 4,50⟩, ⟨5,nz,none,33⟩, ⟨5,ny,none,20⟩, ⟨6,x,none,30⟩, ⟨6,y,some 7,20⟩, ⟨6,y,some 8,20⟩, ⟨6,ny,none,40⟩, ⟨7,x,none,30⟩, ⟨7,z,none,3⟩, ⟨7,y,some 0,50⟩, ⟨8,z,some 0,24⟩, ⟨8,z,some 1,3⟩, ⟨8,z,some 7,33⟩, ⟨8,y,some 2,20⟩],
   [⟨0,nz,ny⟩, ⟨8,z,y⟩, ⟨7,ny,x⟩, ⟨6,x,ny⟩, ⟨5,ny,nz⟩, ⟨4,y,nz⟩, ⟨3,y,nx⟩, ⟨2,nx,y⟩, ⟨1,z,y⟩]⟩,
  [(0,x,-6), (0,z,6), (0,nx,-1)]⟩,
  ⟨⟨[⟨0,z,none,24⟩, ⟨0,y,some 1,50⟩, ⟨1,z,none,28⟩, ⟨1,y,none,30⟩, ⟨2,x,some 1,20⟩, ⟨2,x,some 8,20⟩, ⟨2,y,none,30⟩, ⟨2,nx,none,40⟩, ⟨3,x,some 4,50⟩, ⟨3,z,some 8,3⟩, ⟨3,y,some 2,30⟩, ⟨3,nx,none,20⟩, ⟨3,nz,none,33⟩, ⟨4,x,some 5,50⟩, ⟨4,z,some 8,24⟩, ⟨4,nz,none,24⟩, ⟨5,x,some 6,20⟩, ⟨5,z,some 8,33⟩, ⟨5,nz,none,3⟩, ⟨5,ny,none,30⟩, ⟨6,x,none,40⟩, ⟨6,y,some 7,30⟩, ⟨6,ny,none,30⟩, ⟨7,x,none,20⟩, ⟨7,z,none,8⟩, ⟨7,y,some 0,50⟩, ⟨8,x,some 6,20⟩, ⟨8,z,some 0,24⟩, ⟨8,z,some 1,8⟩, ⟨8,z,some 7,28⟩],
   [⟨0,nz,ny⟩, ⟨8,x,z⟩, ⟨7,ny,x⟩, ⟨6,x,ny⟩, ⟨5,nx,nz⟩, ⟨4,nx,nz⟩, ⟨3,y,nx⟩, ⟨2,nx,y⟩, ⟨1,z,y⟩]⟩,
  [(0,x,-490), (0,z,420), (0,nx,14), (3,x,1)]⟩]

theorem checked6 : checkRows ((candidates.drop 36).take 6) batch6=true := by decide +kernel
end ContactOrder
