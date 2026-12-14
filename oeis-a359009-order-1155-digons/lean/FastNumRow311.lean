import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow311
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof311 : fastRootRowOK 311 cuts311=true := by decide +kernel
theorem derivedNumericRowProof311 : rootRowOK 311 cuts311=true :=
  (fast_root_rows_eq 311 cuts311) ▸ fastNumericRowProof311
def fastNumericRow311 : CheckedRow := ⟨certified311,derivedNumericRowProof311⟩
end Recovery1155
