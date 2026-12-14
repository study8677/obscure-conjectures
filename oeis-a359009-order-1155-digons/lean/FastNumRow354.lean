import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow354
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof354 : fastRootRowOK 354 cuts354=true := by decide +kernel
theorem derivedNumericRowProof354 : rootRowOK 354 cuts354=true :=
  (fast_root_rows_eq 354 cuts354) ▸ fastNumericRowProof354
def fastNumericRow354 : CheckedRow := ⟨certified354,derivedNumericRowProof354⟩
end Recovery1155
