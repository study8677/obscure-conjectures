import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow570
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof570 : fastRootRowOK 570 cuts570=true := by decide +kernel
theorem derivedNumericRowProof570 : rootRowOK 570 cuts570=true :=
  (fast_root_rows_eq 570 cuts570) ▸ fastNumericRowProof570
def fastNumericRow570 : CheckedRow := ⟨certified570,derivedNumericRowProof570⟩
end Recovery1155
