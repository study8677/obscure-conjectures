import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow543
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof543 : fastRootRowOK 543 cuts543=true := by decide +kernel
theorem derivedNumericRowProof543 : rootRowOK 543 cuts543=true :=
  (fast_root_rows_eq 543 cuts543) ▸ fastNumericRowProof543
def fastNumericRow543 : CheckedRow := ⟨certified543,derivedNumericRowProof543⟩
end Recovery1155
