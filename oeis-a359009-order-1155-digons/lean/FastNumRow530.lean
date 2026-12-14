import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow530
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof530 : fastRootRowOK 530 cuts530=true := by decide +kernel
theorem derivedNumericRowProof530 : rootRowOK 530 cuts530=true :=
  (fast_root_rows_eq 530 cuts530) ▸ fastNumericRowProof530
def fastNumericRow530 : CheckedRow := ⟨certified530,derivedNumericRowProof530⟩
end Recovery1155
