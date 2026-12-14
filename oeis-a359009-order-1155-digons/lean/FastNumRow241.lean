import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow241
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof241 : fastRootRowOK 241 cuts241=true := by decide +kernel
theorem derivedNumericRowProof241 : rootRowOK 241 cuts241=true :=
  (fast_root_rows_eq 241 cuts241) ▸ fastNumericRowProof241
def fastNumericRow241 : CheckedRow := ⟨certified241,derivedNumericRowProof241⟩
end Recovery1155
