import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow289
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof289 : fastRootRowOK 289 cuts289=true := by decide +kernel
theorem derivedNumericRowProof289 : rootRowOK 289 cuts289=true :=
  (fast_root_rows_eq 289 cuts289) ▸ fastNumericRowProof289
def fastNumericRow289 : CheckedRow := ⟨certified289,derivedNumericRowProof289⟩
end Recovery1155
