import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow190
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof190 : fastRootRowOK 190 cuts190=true := by decide +kernel
theorem derivedNumericRowProof190 : rootRowOK 190 cuts190=true :=
  (fast_root_rows_eq 190 cuts190) ▸ fastNumericRowProof190
def fastNumericRow190 : CheckedRow := ⟨certified190,derivedNumericRowProof190⟩
end Recovery1155
