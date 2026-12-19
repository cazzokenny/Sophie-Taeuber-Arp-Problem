import Poly.Finite.Block24
import Poly.Finite.Block34
import Poly.Finite.Block44
import Poly.Finite.Block54
import Poly.Finite.Block64
import Poly.Finite.Block74
import Poly.Finite.Block84
import Poly.Finite.Block94
import Poly.Finite.Block104
import Poly.Finite.Block114
import Poly.Finite.Block124
import Poly.Finite.Block134
import Poly.Finite.Block144
import Poly.Finite.Block154
import Poly.Finite.Block164
import Poly.Finite.Block174
import Poly.Finite.Block184
import Poly.Finite.Block194
import Poly.Finite.Block204
import Poly.Finite.Block214
import Poly.Finite.Block224
import Poly.Finite.Block234
import Poly.Finite.Block244
import Poly.Finite.Block254
namespace Poly.Lengths
set_option maxHeartbeats 1200000
theorem finite (m : Nat) (lo : 24 ≤ m) (hi : m < 260) : test m = true := by
  by_cases h24 : m < 34
  · exact range24 m (by omega) h24
  by_cases h34 : m < 44
  · exact range34 m (by omega) h34
  by_cases h44 : m < 54
  · exact range44 m (by omega) h44
  by_cases h54 : m < 64
  · exact range54 m (by omega) h54
  by_cases h64 : m < 74
  · exact range64 m (by omega) h64
  by_cases h74 : m < 84
  · exact range74 m (by omega) h74
  by_cases h84 : m < 94
  · exact range84 m (by omega) h84
  by_cases h94 : m < 104
  · exact range94 m (by omega) h94
  by_cases h104 : m < 114
  · exact range104 m (by omega) h104
  by_cases h114 : m < 124
  · exact range114 m (by omega) h114
  by_cases h124 : m < 134
  · exact range124 m (by omega) h124
  by_cases h134 : m < 144
  · exact range134 m (by omega) h134
  by_cases h144 : m < 154
  · exact range144 m (by omega) h144
  by_cases h154 : m < 164
  · exact range154 m (by omega) h154
  by_cases h164 : m < 174
  · exact range164 m (by omega) h164
  by_cases h174 : m < 184
  · exact range174 m (by omega) h174
  by_cases h184 : m < 194
  · exact range184 m (by omega) h184
  by_cases h194 : m < 204
  · exact range194 m (by omega) h194
  by_cases h204 : m < 214
  · exact range204 m (by omega) h204
  by_cases h214 : m < 224
  · exact range214 m (by omega) h214
  by_cases h224 : m < 234
  · exact range224 m (by omega) h224
  by_cases h234 : m < 244
  · exact range234 m (by omega) h234
  by_cases h244 : m < 254
  · exact range244 m (by omega) h244
  exact range254 m (by omega) hi
theorem distinct (m : Nat) (lo : 24 ≤ m) (hi : m < 260) :
    ((lengths m).map (short (3*m+1+m%2))).Pairwise Unequal :=
  test_sound m (finite m lo hi)
#print axioms distinct
end Poly.Lengths
