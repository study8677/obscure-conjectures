import FiniteRows0
import FiniteRows1
import FiniteRows2
import FiniteRows3
import FiniteRows4
import FiniteRows5

namespace A238822Even.FiniteRelations
theorem rows30 (a b c : Fin 30) :
      selfImp table30 30 0 a.val b.val c.val=true ∧
      selfImp table30 30 1 a.val b.val c.val=true ∧
      tripleCheck table30 30 a.val b.val c.val=true := by
  have casesA : a.val=0 ∨ a.val=1 ∨ a.val=2 ∨ a.val=3 ∨ a.val=4 ∨ a.val=5 ∨ a.val=6 ∨ a.val=7 ∨ a.val=8 ∨ a.val=9 ∨ a.val=10 ∨ a.val=11 ∨ a.val=12 ∨ a.val=13 ∨ a.val=14 ∨ a.val=15 ∨ a.val=16 ∨ a.val=17 ∨ a.val=18 ∨ a.val=19 ∨ a.val=20 ∨ a.val=21 ∨ a.val=22 ∨ a.val=23 ∨ a.val=24 ∨ a.val=25 ∨ a.val=26 ∨ a.val=27 ∨ a.val=28 ∨ a.val=29 := by
    have H := a.isLt
    omega
  rcases casesA with e0|e1|e2|e3|e4|e5|e6|e7|e8|e9|e10|e11|e12|e13|e14|e15|e16|e17|e18|e19|e20|e21|e22|e23|e24|e25|e26|e27|e28|e29
  · simpa only [e0] using row30_0 b c
  · simpa only [e1] using row30_1 b c
  · simpa only [e2] using row30_2 b c
  · simpa only [e3] using row30_3 b c
  · simpa only [e4] using row30_4 b c
  · simpa only [e5] using row30_5 b c
  · simpa only [e6] using row30_6 b c
  · simpa only [e7] using row30_7 b c
  · simpa only [e8] using row30_8 b c
  · simpa only [e9] using row30_9 b c
  · simpa only [e10] using row30_10 b c
  · simpa only [e11] using row30_11 b c
  · simpa only [e12] using row30_12 b c
  · simpa only [e13] using row30_13 b c
  · simpa only [e14] using row30_14 b c
  · simpa only [e15] using row30_15 b c
  · simpa only [e16] using row30_16 b c
  · simpa only [e17] using row30_17 b c
  · simpa only [e18] using row30_18 b c
  · simpa only [e19] using row30_19 b c
  · simpa only [e20] using row30_20 b c
  · simpa only [e21] using row30_21 b c
  · simpa only [e22] using row30_22 b c
  · simpa only [e23] using row30_23 b c
  · simpa only [e24] using row30_24 b c
  · simpa only [e25] using row30_25 b c
  · simpa only [e26] using row30_26 b c
  · simpa only [e27] using row30_27 b c
  · simpa only [e28] using row30_28 b c
  · simpa only [e29] using row30_29 b c
end A238822Even.FiniteRelations

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if !env.isImportedConst name then
      if let .axiomInfo _ := info then throwError "custom axiom"
      for a in ← Lean.collectAxioms name do
        unless #[`propext,`Classical.choice,`Quot.sound].contains a do
          throwError m!"unexpected axiom {a}"
      count := count + 1
  logInfo m!"audited {count} local declarations"
