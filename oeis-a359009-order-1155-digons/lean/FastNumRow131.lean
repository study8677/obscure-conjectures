import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow131
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof131 : fastRootRowOK 131 cuts131=true := by decide +kernel
theorem derivedNumericRowProof131 : rootRowOK 131 cuts131=true :=
  (fast_root_rows_eq 131 cuts131) ▸ fastNumericRowProof131
def fastNumericRow131 : CheckedRow := ⟨certified131,derivedNumericRowProof131⟩
end Recovery1155
