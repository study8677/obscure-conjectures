import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow162
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof162 : fastRootRowOK 162 cuts162=true := by decide +kernel
theorem derivedNumericRowProof162 : rootRowOK 162 cuts162=true :=
  (fast_root_rows_eq 162 cuts162) ▸ fastNumericRowProof162
def fastNumericRow162 : CheckedRow := ⟨certified162,derivedNumericRowProof162⟩
end Recovery1155
