import OddPolygonLowerThrough159
import OddPolygonOrder161
import OddPolygonOrder163
import OddPolygonOrder165
import OddPolygonOrder167
import OddPolygonOrder169
import OddPolygonOrder171
import OddPolygonOrder173
import OddPolygonOrder175

namespace A359009.OddPolygonLowerThrough175
open Lean.Grind Std OddPolygonCheckedSmallOrders

theorem complete (n : Nat) (L : 3≤n) (U : n≤175) (O : n%2=1) : KernelCensus n := by
  by_cases H : n≤159
  · exact OddPolygonLowerThrough159.complete n L H O
  by_cases H161 : n=161
  · subst n
    exact OddPolygonOrder161.check161
  by_cases H163 : n=163
  · subst n
    exact OddPolygonOrder163.check163
  by_cases H165 : n=165
  · subst n
    exact OddPolygonOrder165.check165
  by_cases H167 : n=167
  · subst n
    exact OddPolygonOrder167.check167
  by_cases H169 : n=169
  · subst n
    exact OddPolygonOrder169.check169
  by_cases H171 : n=171
  · subst n
    exact OddPolygonOrder171.check171
  by_cases H173 : n=173
  · subst n
    exact OddPolygonOrder173.check173
  by_cases H175 : n=175
  · subst n
    exact OddPolygonOrder175.check175
  omega

theorem no_literal_digons_through_175 (n : Nat) (L : 3≤n) (U : n≤175) (O : n%2=1) :
    HasNoDigon n := ordered_phase_no_literal_digon n L O (complete n L U O)

end A359009.OddPolygonLowerThrough175
