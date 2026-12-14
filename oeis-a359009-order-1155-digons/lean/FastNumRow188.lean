import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow188
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof188 : fastRootRowOK 188 cuts188=true := by decide +kernel
theorem derivedNumericRowProof188 : rootRowOK 188 cuts188=true :=
  (fast_root_rows_eq 188 cuts188) ▸ fastNumericRowProof188
def fastNumericRow188 : CheckedRow := ⟨certified188,derivedNumericRowProof188⟩
end Recovery1155
