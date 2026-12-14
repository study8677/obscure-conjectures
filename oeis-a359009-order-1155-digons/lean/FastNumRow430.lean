import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow430
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof430 : fastRootRowOK 430 cuts430=true := by decide +kernel
theorem derivedNumericRowProof430 : rootRowOK 430 cuts430=true :=
  (fast_root_rows_eq 430 cuts430) ▸ fastNumericRowProof430
def fastNumericRow430 : CheckedRow := ⟨certified430,derivedNumericRowProof430⟩
end Recovery1155
