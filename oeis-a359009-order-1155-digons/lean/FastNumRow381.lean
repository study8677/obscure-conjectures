import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow381
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof381 : fastRootRowOK 381 cuts381=true := by decide +kernel
theorem derivedNumericRowProof381 : rootRowOK 381 cuts381=true :=
  (fast_root_rows_eq 381 cuts381) ▸ fastNumericRowProof381
def fastNumericRow381 : CheckedRow := ⟨certified381,derivedNumericRowProof381⟩
end Recovery1155
