import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow519
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof519 : fastRootRowOK 519 cuts519=true := by decide +kernel
theorem derivedNumericRowProof519 : rootRowOK 519 cuts519=true :=
  (fast_root_rows_eq 519 cuts519) ▸ fastNumericRowProof519
def fastNumericRow519 : CheckedRow := ⟨certified519,derivedNumericRowProof519⟩
end Recovery1155
