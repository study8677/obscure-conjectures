import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow350
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof350 : fastRootRowOK 350 cuts350=true := by decide +kernel
theorem derivedNumericRowProof350 : rootRowOK 350 cuts350=true :=
  (fast_root_rows_eq 350 cuts350) ▸ fastNumericRowProof350
def fastNumericRow350 : CheckedRow := ⟨certified350,derivedNumericRowProof350⟩
end Recovery1155
