import Plus.ContactScale
open Poly
namespace ContactOrder
open Normal
set_option maxHeartbeats 12000000
set_option maxRecDepth 16384

/-- Zero-based records 24 through 29 in Poly.candidates. -/
def batch4 : List Certificate := [
  ⟨⟨[⟨0,z,some 1,378⟩, ⟨0,y,some 7,35⟩, ⟨0,ny,none,413⟩, ⟨1,x,none,378⟩, ⟨1,y,some 2,84⟩, ⟨1,y,some 7,329⟩, ⟨1,ny,none,35⟩, ⟨2,x,none,126⟩, ⟨2,z,none,420⟩, ⟨3,x,some 2,210⟩, ⟨3,z,none,84⟩, ⟨3,y,none,363⟩, ⟨4,z,some 3,294⟩, ⟨4,y,none,141⟩, ⟨4,nx,none,294⟩, ⟨5,x,some 6,126⟩, ⟨5,x,some 8,336⟩, ⟨5,y,some 4,252⟩, ⟨5,nx,none,210⟩, ⟨5,nz,none,252⟩, ⟨6,x,some 0,378⟩, ⟨6,y,some 7,56⟩, ⟨6,y,some 8,252⟩, ⟨6,nz,none,252⟩, ⟨6,ny,none,56⟩, ⟨7,z,some 2,336⟩, ⟨7,y,some 3,84⟩, ⟨8,x,some 7,336⟩, ⟨8,y,some 3,69⟩, ⟨8,y,some 4,183⟩],
   [⟨0,z,ny⟩, ⟨8,x,y⟩, ⟨7,y,z⟩, ⟨6,nx,nz⟩, ⟨5,y,nx⟩, ⟨4,z,y⟩, ⟨3,x,z⟩, ⟨2,ny,x⟩, ⟨1,x,ny⟩]⟩,
  [(0,x,-104), (0,z,-1404), (3,nx,-1)]⟩,
  ⟨⟨[⟨0,x,some 1,189⟩, ⟨0,x,some 2,189⟩, ⟨0,y,some 7,56⟩, ⟨0,y,some 8,252⟩, ⟨0,nz,none,252⟩, ⟨0,ny,none,56⟩, ⟨1,x,none,189⟩, ⟨1,y,some 2,448⟩, ⟨1,ny,none,448⟩, ⟨2,x,none,189⟩, ⟨2,y,some 3,84⟩, ⟨2,y,some 7,364⟩, ⟨3,x,none,126⟩, ⟨3,z,none,420⟩, ⟨4,x,some 3,210⟩, ⟨4,z,none,84⟩, ⟨4,y,none,216⟩, ⟨5,x,some 4,294⟩, ⟨5,y,none,288⟩, ⟨5,nx,none,294⟩, ⟨6,x,some 0,126⟩, ⟨6,x,some 8,336⟩, ⟨6,y,some 5,252⟩, ⟨6,nx,none,210⟩, ⟨6,nz,none,252⟩, ⟨7,z,some 3,336⟩, ⟨7,y,some 4,84⟩, ⟨8,x,some 7,336⟩, ⟨8,y,some 4,216⟩, ⟨8,y,some 5,36⟩],
   [⟨8,y,x⟩, ⟨7,y,z⟩, ⟨6,nx,y⟩, ⟨5,nx,y⟩, ⟨4,x,z⟩, ⟨3,ny,x⟩, ⟨2,x,ny⟩, ⟨1,x,ny⟩, ⟨0,nz,ny⟩]⟩,
  [(0,x,403), (0,z,403), (1,z,31), (4,nx,-1)]⟩,
  ⟨⟨[⟨0,x,some 1,189⟩, ⟨0,x,some 2,189⟩, ⟨0,y,some 7,56⟩, ⟨0,y,some 8,252⟩, ⟨0,nz,none,252⟩, ⟨0,ny,none,56⟩, ⟨1,x,none,189⟩, ⟨1,y,some 2,448⟩, ⟨1,ny,none,448⟩, ⟨2,x,none,189⟩, ⟨2,y,some 3,84⟩, ⟨2,y,some 7,364⟩, ⟨3,x,none,126⟩, ⟨3,z,none,420⟩, ⟨4,x,some 3,210⟩, ⟨4,z,none,84⟩, ⟨4,y,none,363⟩, ⟨5,z,some 4,294⟩, ⟨5,y,none,141⟩, ⟨5,nx,none,294⟩, ⟨6,x,some 0,126⟩, ⟨6,x,some 8,336⟩, ⟨6,y,some 5,252⟩, ⟨6,nx,none,210⟩, ⟨6,nz,none,252⟩, ⟨7,z,some 3,336⟩, ⟨7,y,some 4,84⟩, ⟨8,x,some 7,336⟩, ⟨8,y,some 4,69⟩, ⟨8,y,some 5,183⟩],
   [⟨8,y,x⟩, ⟨7,y,z⟩, ⟨6,nx,y⟩, ⟨5,z,y⟩, ⟨4,x,z⟩, ⟨3,ny,x⟩, ⟨2,x,ny⟩, ⟨1,x,ny⟩, ⟨0,nz,ny⟩]⟩,
  [(0,x,676), (0,z,676), (1,z,52), (4,nx,-1)]⟩,
  ⟨⟨[⟨0,z,some 2,189⟩, ⟨0,y,some 6,84⟩, ⟨0,y,some 7,112⟩, ⟨0,y,some 8,252⟩, ⟨0,nz,none,189⟩, ⟨1,z,some 2,189⟩, ⟨1,y,some 0,448⟩, ⟨1,nz,none,189⟩, ⟨1,ny,none,448⟩, ⟨2,x,none,252⟩, ⟨2,z,some 3,126⟩, ⟨2,y,some 7,308⟩, ⟨2,ny,none,56⟩, ⟨3,x,none,252⟩, ⟨3,z,none,210⟩, ⟨3,y,some 4,252⟩, ⟨4,z,none,144⟩, ⟨4,y,some 5,588⟩, ⟨5,z,none,150⟩, ⟨5,y,none,504⟩, ⟨5,nx,none,84⟩, ⟨6,x,some 8,336⟩, ⟨6,z,some 4,144⟩, ⟨6,z,some 5,66⟩, ⟨6,nx,none,420⟩, ⟨6,nz,none,126⟩, ⟨7,z,some 3,336⟩, ⟨7,y,some 4,84⟩, ⟨8,x,some 7,336⟩, ⟨8,y,some 4,252⟩],
   [⟨0,nz,ny⟩, ⟨8,x,y⟩, ⟨7,y,z⟩, ⟨6,nz,nx⟩, ⟨5,y,z⟩, ⟨4,ny,z⟩, ⟨3,z,x⟩, ⟨2,nz,x⟩, ⟨1,nz,ny⟩]⟩,
  [(0,x,303), (0,z,1414), (4,y,2)]⟩,
  ⟨⟨[⟨0,z,some 2,189⟩, ⟨0,y,some 6,84⟩, ⟨0,y,some 7,112⟩, ⟨0,y,some 8,252⟩, ⟨0,nz,none,189⟩, ⟨1,z,some 2,189⟩, ⟨1,y,some 0,448⟩, ⟨1,nz,none,189⟩, ⟨1,ny,none,448⟩, ⟨2,x,none,252⟩, ⟨2,z,some 3,126⟩, ⟨2,y,some 7,308⟩, ⟨2,ny,none,56⟩, ⟨3,x,none,252⟩, ⟨3,z,none,210⟩, ⟨3,y,some 4,252⟩, ⟨4,z,none,294⟩, ⟨4,y,none,141⟩, ⟨5,x,some 4,294⟩, ⟨5,y,none,363⟩, ⟨5,nx,none,84⟩, ⟨6,x,some 8,336⟩, ⟨6,z,some 5,210⟩, ⟨6,nx,none,420⟩, ⟨6,nz,none,126⟩, ⟨7,z,some 3,336⟩, ⟨7,y,some 4,84⟩, ⟨8,x,some 7,336⟩, ⟨8,y,some 4,99⟩, ⟨8,y,some 5,153⟩],
   [⟨0,nz,ny⟩, ⟨8,x,y⟩, ⟨7,y,z⟩, ⟨6,nz,nx⟩, ⟨5,nx,y⟩, ⟨4,y,z⟩, ⟨3,z,x⟩, ⟨2,nz,x⟩, ⟨1,nz,ny⟩]⟩,
  [(0,x,60), (0,z,280), (4,nx,1)]⟩,
  ⟨⟨[⟨0,z,some 2,189⟩, ⟨0,y,some 6,84⟩, ⟨0,y,some 7,112⟩, ⟨0,y,some 8,252⟩, ⟨0,nz,none,189⟩, ⟨1,z,some 2,189⟩, ⟨1,y,some 0,448⟩, ⟨1,nz,none,189⟩, ⟨1,ny,none,448⟩, ⟨2,x,none,252⟩, ⟨2,z,some 3,126⟩, ⟨2,y,some 7,308⟩, ⟨2,ny,none,56⟩, ⟨3,x,none,252⟩, ⟨3,z,none,210⟩, ⟨3,y,some 4,252⟩, ⟨4,z,none,294⟩, ⟨4,y,none,288⟩, ⟨5,z,some 4,294⟩, ⟨5,y,none,216⟩, ⟨5,nx,none,84⟩, ⟨6,x,some 8,336⟩, ⟨6,z,some 5,210⟩, ⟨6,nx,none,420⟩, ⟨6,nz,none,126⟩, ⟨7,z,some 3,336⟩, ⟨7,y,some 4,36⟩, ⟨7,y,some 5,48⟩, ⟨8,x,some 7,336⟩, ⟨8,y,some 5,252⟩],
   [⟨0,nz,ny⟩, ⟨8,x,y⟩, ⟨7,y,z⟩, ⟨6,nz,nx⟩, ⟨5,z,y⟩, ⟨4,y,z⟩, ⟨3,z,x⟩, ⟨2,nz,x⟩, ⟨1,nz,ny⟩]⟩,
  [(0,x,123), (0,z,574), (4,nx,1)]⟩]

theorem checked4 : checkRows ((candidates.drop 24).take 6) batch4=true := by decide +kernel
end ContactOrder
