import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow135
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof135 : fastRootRowOK 135 cuts135=true := by decide +kernel
theorem derivedNumericRowProof135 : rootRowOK 135 cuts135=true :=
  (fast_root_rows_eq 135 cuts135) ▸ fastNumericRowProof135
def fastNumericRow135 : CheckedRow := ⟨certified135,derivedNumericRowProof135⟩
end Recovery1155
