import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow382
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof382 : fastRootRowOK 382 cuts382=true := by decide +kernel
theorem derivedNumericRowProof382 : rootRowOK 382 cuts382=true :=
  (fast_root_rows_eq 382 cuts382) ▸ fastNumericRowProof382
def fastNumericRow382 : CheckedRow := ⟨certified382,derivedNumericRowProof382⟩
end Recovery1155
