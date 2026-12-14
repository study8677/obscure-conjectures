import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow187
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof187 : fastRootRowOK 187 cuts187=true := by decide +kernel
theorem derivedNumericRowProof187 : rootRowOK 187 cuts187=true :=
  (fast_root_rows_eq 187 cuts187) ▸ fastNumericRowProof187
def fastNumericRow187 : CheckedRow := ⟨certified187,derivedNumericRowProof187⟩
end Recovery1155
