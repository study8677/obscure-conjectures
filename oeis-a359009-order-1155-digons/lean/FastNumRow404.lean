import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow404
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof404 : fastRootRowOK 404 cuts404=true := by decide +kernel
theorem derivedNumericRowProof404 : rootRowOK 404 cuts404=true :=
  (fast_root_rows_eq 404 cuts404) ▸ fastNumericRowProof404
def fastNumericRow404 : CheckedRow := ⟨certified404,derivedNumericRowProof404⟩
end Recovery1155
