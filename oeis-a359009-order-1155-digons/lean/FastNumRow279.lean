import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow279
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof279 : fastRootRowOK 279 cuts279=true := by decide +kernel
theorem derivedNumericRowProof279 : rootRowOK 279 cuts279=true :=
  (fast_root_rows_eq 279 cuts279) ▸ fastNumericRowProof279
def fastNumericRow279 : CheckedRow := ⟨certified279,derivedNumericRowProof279⟩
end Recovery1155
