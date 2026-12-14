import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow247
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof247 : fastRootRowOK 247 cuts247=true := by decide +kernel
theorem derivedNumericRowProof247 : rootRowOK 247 cuts247=true :=
  (fast_root_rows_eq 247 cuts247) ▸ fastNumericRowProof247
def fastNumericRow247 : CheckedRow := ⟨certified247,derivedNumericRowProof247⟩
end Recovery1155
