import OddPolygonLowerThrough95
import OddPolygonOrder97
import OddPolygonOrder99
import OddPolygonOrder101
import OddPolygonOrder103
import OddPolygonOrder105
import OddPolygonOrder107
import OddPolygonOrder109
import OddPolygonOrder111

namespace A359009.OddPolygonLowerThrough111
open Lean.Grind Std OddPolygonCheckedSmallOrders

theorem complete (n : Nat) (L : 3≤n) (U : n≤111) (O : n%2=1) : KernelCensus n := by
  by_cases H : n≤95
  · exact OddPolygonLowerThrough95.complete n L H O
  by_cases H97 : n=97
  · subst n
    exact OddPolygonOrder97.check97
  by_cases H99 : n=99
  · subst n
    exact OddPolygonOrder99.check99
  by_cases H101 : n=101
  · subst n
    exact OddPolygonOrder101.check101
  by_cases H103 : n=103
  · subst n
    exact OddPolygonOrder103.check103
  by_cases H105 : n=105
  · subst n
    exact OddPolygonOrder105.check105
  by_cases H107 : n=107
  · subst n
    exact OddPolygonOrder107.check107
  by_cases H109 : n=109
  · subst n
    exact OddPolygonOrder109.check109
  by_cases H111 : n=111
  · subst n
    exact OddPolygonOrder111.check111
  omega

theorem no_literal_digons_through_111 (n : Nat) (L : 3≤n) (U : n≤111) (O : n%2=1) :
    HasNoDigon n := ordered_phase_no_literal_digon n L O (complete n L U O)

end A359009.OddPolygonLowerThrough111
