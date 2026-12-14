import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow340
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof340 : fastRootRowOK 340 cuts340=true := by decide +kernel
theorem derivedNumericRowProof340 : rootRowOK 340 cuts340=true :=
  (fast_root_rows_eq 340 cuts340) ▸ fastNumericRowProof340
def fastNumericRow340 : CheckedRow := ⟨certified340,derivedNumericRowProof340⟩
end Recovery1155
