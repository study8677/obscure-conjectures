import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow334
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof334 : fastRootRowOK 334 cuts334=true := by decide +kernel
theorem derivedNumericRowProof334 : rootRowOK 334 cuts334=true :=
  (fast_root_rows_eq 334 cuts334) ▸ fastNumericRowProof334
def fastNumericRow334 : CheckedRow := ⟨certified334,derivedNumericRowProof334⟩
end Recovery1155
