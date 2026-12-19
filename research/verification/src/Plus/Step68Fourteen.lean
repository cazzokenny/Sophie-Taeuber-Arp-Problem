import Plus.Step68PairCover
import Poly.Strip11
import Poly.Strip13
import Poly.Strip17
import Poly.Strip19
import Poly.Strip23
import Poly.Strip29
import Poly.Strip31
import Poly.Strip37
import Poly.Strip41
import Poly.Strip43
import Poly.Strip47
import Poly.Strip53
import Poly.Strip59
import Poly.Strip61
open Poly
namespace Twin68
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

theorem order11 : realized 11 := by
  obtain ⟨n,w,h,_,z,y⟩ := certStrip11
  exact fromRows (a:=1) (b:=2) (by decide) n w h z (by decide +kernel) y (by decide +kernel)

theorem order13 : realized 13 := by
  obtain ⟨n,w,h,_,z,y⟩ := certStrip13
  exact fromRows (a:=2) (b:=3) (by decide) n w h z (by decide +kernel) y (by decide +kernel)

theorem order17 : realized 17 := by
  obtain ⟨n,w,h,_,z,y⟩ := certStrip17
  exact fromRows (a:=3) (b:=4) (by decide) n w h z (by decide +kernel) y (by decide +kernel)

theorem order19 : realized 19 := by
  obtain ⟨n,w,h,_,z,y⟩ := certStrip19
  exact fromRows (a:=4) (b:=5) (by decide) n w h z (by decide +kernel) y (by decide +kernel)

theorem order23 : realized 23 := by
  obtain ⟨n,w,h,_,z,y⟩ := certStrip23
  exact fromRows (a:=5) (b:=6) (by decide) n w h z (by decide +kernel) y (by decide +kernel)

theorem order29 : realized 29 := by
  obtain ⟨n,w,h,_,z,y⟩ := certStrip29
  exact fromRows (a:=7) (b:=8) (by decide) n w h z (by decide +kernel) y (by decide +kernel)

theorem order31 : realized 31 := by
  obtain ⟨n,w,h,_,z,y⟩ := certStrip31
  exact fromRows (a:=8) (b:=9) (by decide) n w h z (by decide +kernel) y (by decide +kernel)

theorem order37 : realized 37 := by
  obtain ⟨n,w,h,_,z,y⟩ := certStrip37
  exact fromRows (a:=10) (b:=11) (by decide) n w h z (by decide +kernel) y (by decide +kernel)

theorem order41 : realized 41 := by
  obtain ⟨n,w,h,_,z,y⟩ := certStrip41
  exact fromRows (a:=11) (b:=12) (by decide) n w h z (by decide +kernel) y (by decide +kernel)

theorem order43 : realized 43 := by
  obtain ⟨n,w,h,_,z,y⟩ := certStrip43
  exact fromRows (a:=12) (b:=13) (by decide) n w h z (by decide +kernel) y (by decide +kernel)

theorem order47 : realized 47 := by
  obtain ⟨n,w,h,_,z,y⟩ := certStrip47
  exact fromRows (a:=13) (b:=14) (by decide) n w h z (by decide +kernel) y (by decide +kernel)

theorem order53 : realized 53 := by
  obtain ⟨n,w,h,_,z,y⟩ := certStrip53
  exact fromRows (a:=15) (b:=16) (by decide) n w h z (by decide +kernel) y (by decide +kernel)

theorem order59 : realized 59 := by
  obtain ⟨n,w,h,_,z,y⟩ := certStrip59
  exact fromRows (a:=17) (b:=18) (by decide) n w h z (by decide +kernel) y (by decide +kernel)

theorem order61 : realized 61 := by
  obtain ⟨n,w,h,_,z,y⟩ := certStrip61
  exact fromRows (a:=18) (b:=19) (by decide) n w h z (by decide +kernel) y (by decide +kernel)

theorem fourteen : ∀ n∈[11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61], realized n := by
  simp only [List.forall_mem_cons,List.not_mem_nil]
  exact ⟨order11,order13,order17,order19,order23,order29,order31,order37,order41,order43,order47,order53,order59,order61,fun _ h => h.elim⟩
end Twin68
