import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow523
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof523 : fastRootRowOK 523 cuts523=true := by decide +kernel
theorem derivedNumericRowProof523 : rootRowOK 523 cuts523=true :=
  (fast_root_rows_eq 523 cuts523) ▸ fastNumericRowProof523
def fastNumericRow523 : CheckedRow := ⟨certified523,derivedNumericRowProof523⟩
end Recovery1155
