import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow488
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof488 : fastRootRowOK 488 cuts488=true := by decide +kernel
theorem derivedNumericRowProof488 : rootRowOK 488 cuts488=true :=
  (fast_root_rows_eq 488 cuts488) ▸ fastNumericRowProof488
def fastNumericRow488 : CheckedRow := ⟨certified488,derivedNumericRowProof488⟩
end Recovery1155
