import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow052
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof052 : fastRootRowOK 52 cuts052=true := by decide +kernel
theorem derivedNumericRowProof052 : rootRowOK 52 cuts052=true :=
  (fast_root_rows_eq 52 cuts052) ▸ fastNumericRowProof052
def fastNumericRow052 : CheckedRow := ⟨certified052,derivedNumericRowProof052⟩
end Recovery1155
