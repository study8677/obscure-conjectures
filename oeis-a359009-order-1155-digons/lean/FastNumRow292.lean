import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow292
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof292 : fastRootRowOK 292 cuts292=true := by decide +kernel
theorem derivedNumericRowProof292 : rootRowOK 292 cuts292=true :=
  (fast_root_rows_eq 292 cuts292) ▸ fastNumericRowProof292
def fastNumericRow292 : CheckedRow := ⟨certified292,derivedNumericRowProof292⟩
end Recovery1155
