import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow394
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof394 : fastRootRowOK 394 cuts394=true := by decide +kernel
theorem derivedNumericRowProof394 : rootRowOK 394 cuts394=true :=
  (fast_root_rows_eq 394 cuts394) ▸ fastNumericRowProof394
def fastNumericRow394 : CheckedRow := ⟨certified394,derivedNumericRowProof394⟩
end Recovery1155
