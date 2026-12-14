import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow521
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof521 : fastRootRowOK 521 cuts521=true := by decide +kernel
theorem derivedNumericRowProof521 : rootRowOK 521 cuts521=true :=
  (fast_root_rows_eq 521 cuts521) ▸ fastNumericRowProof521
def fastNumericRow521 : CheckedRow := ⟨certified521,derivedNumericRowProof521⟩
end Recovery1155
