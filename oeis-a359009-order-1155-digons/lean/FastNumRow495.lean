import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow495
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof495 : fastRootRowOK 495 cuts495=true := by decide +kernel
theorem derivedNumericRowProof495 : rootRowOK 495 cuts495=true :=
  (fast_root_rows_eq 495 cuts495) ▸ fastNumericRowProof495
def fastNumericRow495 : CheckedRow := ⟨certified495,derivedNumericRowProof495⟩
end Recovery1155
