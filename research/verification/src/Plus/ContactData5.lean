import Plus.ContactScale
open Poly
namespace ContactOrder
open Normal
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

/-- Zero-based records 30 through 35 in Poly.candidates. -/
def batch5 : List Certificate := [
  ⟨⟨[⟨0,x,none,252⟩, ⟨0,z,some 1,126⟩, ⟨0,y,some 7,308⟩, ⟨0,ny,none,56⟩, ⟨1,x,none,252⟩, ⟨1,z,none,210⟩, ⟨1,y,some 2,252⟩, ⟨2,z,none,294⟩, ⟨2,y,none,288⟩, ⟨3,z,some 2,294⟩, ⟨3,y,none,216⟩, ⟨3,nx,none,84⟩, ⟨4,x,some 8,336⟩, ⟨4,z,some 3,210⟩, ⟨4,nx,none,420⟩, ⟨4,nz,none,126⟩, ⟨5,x,some 6,378⟩, ⟨5,y,some 4,84⟩, ⟨5,y,some 7,77⟩, ⟨5,y,some 8,252⟩, ⟨5,nz,none,378⟩, ⟨5,ny,none,35⟩, ⟨6,z,some 0,378⟩, ⟨6,y,some 7,35⟩, ⟨6,ny,none,413⟩, ⟨7,z,some 1,336⟩, ⟨7,y,some 2,36⟩, ⟨7,y,some 3,48⟩, ⟨8,x,some 7,336⟩, ⟨8,y,some 3,252⟩],
   [⟨8,x,y⟩, ⟨7,y,z⟩, ⟨6,nx,z⟩, ⟨5,ny,nz⟩, ⟨4,nz,nx⟩, ⟨3,z,y⟩, ⟨2,y,z⟩, ⟨1,z,x⟩, ⟨0,x,ny⟩]⟩,
  [(0,z,-697), (0,y,-697), (0,nx,-1394), (2,nx,-34), (5,x,1)]⟩,
  ⟨⟨[⟨0,x,none,84⟩, ⟨0,z,some 1,210⟩, ⟨0,y,some 7,153⟩, ⟨0,ny,none,363⟩, ⟨1,x,none,420⟩, ⟨1,z,none,126⟩, ⟨1,y,some 2,84⟩, ⟨2,z,none,378⟩, ⟨2,y,none,224⟩, ⟨3,z,some 2,378⟩, ⟨3,y,none,35⟩, ⟨4,x,some 3,378⟩, ⟨4,y,none,245⟩, ⟨4,nx,none,252⟩, ⟨5,z,some 4,126⟩, ⟨5,z,some 8,336⟩, ⟨5,nx,none,252⟩, ⟨5,nz,none,210⟩, ⟨6,x,some 0,294⟩, ⟨6,y,some 5,252⟩, ⟨6,y,some 7,99⟩, ⟨6,y,some 8,84⟩, ⟨6,nz,none,294⟩, ⟨6,ny,none,141⟩, ⟨7,x,some 1,336⟩, ⟨7,y,some 2,140⟩, ⟨7,y,some 3,112⟩, ⟨8,x,some 7,336⟩, ⟨8,y,some 3,301⟩, ⟨8,y,some 4,119⟩],
   [⟨8,nz,y⟩, ⟨7,y,x⟩, ⟨6,x,ny⟩, ⟨5,nz,nx⟩, ⟨4,nx,y⟩, ⟨3,z,y⟩, ⟨2,y,z⟩, ⟨1,z,x⟩, ⟨0,x,ny⟩]⟩,
  [(0,z,-2250), (0,y,-750), (0,nx,-225), (2,nx,-1)]⟩,
  ⟨⟨[⟨0,x,none,84⟩, ⟨0,z,some 1,210⟩, ⟨0,y,some 7,153⟩, ⟨0,ny,none,363⟩, ⟨1,x,none,420⟩, ⟨1,z,none,126⟩, ⟨1,y,some 2,84⟩, ⟨2,z,none,378⟩, ⟨2,y,none,224⟩, ⟨3,z,some 2,378⟩, ⟨3,y,none,224⟩, ⟨4,z,some 3,378⟩, ⟨4,y,none,56⟩, ⟨4,nx,none,252⟩, ⟨5,z,some 4,126⟩, ⟨5,z,some 8,336⟩, ⟨5,nx,none,252⟩, ⟨5,nz,none,210⟩, ⟨6,x,some 0,294⟩, ⟨6,y,some 5,252⟩, ⟨6,y,some 7,99⟩, ⟨6,y,some 8,84⟩, ⟨6,nz,none,294⟩, ⟨6,ny,none,141⟩, ⟨7,x,some 1,336⟩, ⟨7,y,some 2,140⟩, ⟨7,y,some 3,112⟩, ⟨8,x,some 7,336⟩, ⟨8,y,some 3,112⟩, ⟨8,y,some 4,308⟩],
   [⟨8,nz,y⟩, ⟨7,y,x⟩, ⟨6,x,ny⟩, ⟨5,nz,nx⟩, ⟨4,z,y⟩, ⟨3,z,y⟩, ⟨2,y,z⟩, ⟨1,z,x⟩, ⟨0,x,ny⟩]⟩,
  [(0,z,-2250), (0,y,-750), (0,nx,-225), (2,nx,-1)]⟩,
  ⟨⟨[⟨0,z,some 2,144⟩, ⟨0,y,some 6,252⟩, ⟨0,y,some 7,84⟩, ⟨0,y,some 8,252⟩, ⟨0,nz,none,144⟩, ⟨1,x,none,84⟩, ⟨1,z,some 2,66⟩, ⟨1,y,some 0,588⟩, ⟨1,nz,none,150⟩, ⟨1,ny,none,504⟩, ⟨2,x,none,420⟩, ⟨2,z,none,126⟩, ⟨2,y,some 3,84⟩, ⟨3,z,none,189⟩, ⟨3,y,some 4,448⟩, ⟨4,z,none,189⟩, ⟨4,y,none,448⟩, ⟨5,z,some 3,189⟩, ⟨5,z,some 4,189⟩, ⟨5,y,none,56⟩, ⟨5,nx,none,252⟩, ⟨6,z,some 5,126⟩, ⟨6,z,some 8,336⟩, ⟨6,nx,none,252⟩, ⟨6,nz,none,210⟩, ⟨7,x,some 2,336⟩, ⟨7,y,some 3,364⟩, ⟨7,y,some 5,56⟩, ⟨8,z,some 7,336⟩, ⟨8,y,some 5,252⟩],
   [⟨0,nz,ny⟩, ⟨8,z,y⟩, ⟨7,x,y⟩, ⟨6,nz,nx⟩, ⟨5,z,y⟩, ⟨4,y,z⟩, ⟨3,ny,z⟩, ⟨2,z,x⟩, ⟨1,x,nz⟩]⟩,
  [(0,x,22360), (0,z,-116272), (3,y,-86), (3,nx,1)]⟩,
  ⟨⟨[⟨0,z,some 2,144⟩, ⟨0,y,some 6,252⟩, ⟨0,y,some 7,252⟩, ⟨0,y,some 8,84⟩, ⟨0,nz,none,144⟩, ⟨1,x,none,84⟩, ⟨1,z,some 2,66⟩, ⟨1,y,some 0,588⟩, ⟨1,nz,none,150⟩, ⟨1,ny,none,504⟩, ⟨2,x,none,420⟩, ⟨2,z,none,126⟩, ⟨2,y,some 3,84⟩, ⟨3,z,none,378⟩, ⟨3,y,none,35⟩, ⟨4,x,some 3,378⟩, ⟨4,y,none,224⟩, ⟨5,x,some 4,378⟩, ⟨5,y,none,245⟩, ⟨5,nx,none,252⟩, ⟨6,z,some 5,126⟩, ⟨6,z,some 8,336⟩, ⟨6,nx,none,252⟩, ⟨6,nz,none,210⟩, ⟨7,x,some 2,336⟩, ⟨7,y,some 3,252⟩, ⟨8,x,some 7,336⟩, ⟨8,y,some 3,77⟩, ⟨8,y,some 4,224⟩, ⟨8,y,some 5,119⟩],
   [⟨0,nz,ny⟩, ⟨8,nz,x⟩, ⟨7,x,y⟩, ⟨6,nz,nx⟩, ⟨5,nx,y⟩, ⟨4,x,y⟩, ⟨3,y,z⟩, ⟨2,z,x⟩, ⟨1,x,nz⟩]⟩,
  [(0,x,30), (0,z,-156), (3,nx,-1)]⟩,
  ⟨⟨[⟨0,z,some 2,144⟩, ⟨0,y,some 6,252⟩, ⟨0,y,some 7,84⟩, ⟨0,y,some 8,252⟩, ⟨0,nz,none,144⟩, ⟨1,x,none,84⟩, ⟨1,z,some 2,66⟩, ⟨1,y,some 0,588⟩, ⟨1,nz,none,150⟩, ⟨1,ny,none,504⟩, ⟨2,x,none,420⟩, ⟨2,z,none,126⟩, ⟨2,y,some 3,84⟩, ⟨3,z,none,378⟩, ⟨3,y,none,35⟩, ⟨4,x,some 3,378⟩, ⟨4,y,none,224⟩, ⟨5,x,some 4,378⟩, ⟨5,y,none,245⟩, ⟨5,nx,none,252⟩, ⟨6,z,some 5,126⟩, ⟨6,z,some 8,336⟩, ⟨6,nx,none,252⟩, ⟨6,nz,none,210⟩, ⟨7,x,some 2,336⟩, ⟨7,y,some 3,329⟩, ⟨7,y,some 4,91⟩, ⟨8,z,some 7,336⟩, ⟨8,y,some 4,133⟩, ⟨8,y,some 5,119⟩],
   [⟨0,nz,ny⟩, ⟨8,z,y⟩, ⟨7,x,y⟩, ⟨6,nz,nx⟩, ⟨5,nx,y⟩, ⟨4,x,y⟩, ⟨3,y,z⟩, ⟨2,z,x⟩, ⟨1,x,nz⟩]⟩,
  [(0,x,30), (0,z,-156), (3,nx,-1)]⟩]

theorem checked5 : checkRows ((candidates.drop 30).take 6) batch5=true := by decide +kernel
end ContactOrder
