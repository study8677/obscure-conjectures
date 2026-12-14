import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow238
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof238 : fastRootRowOK 238 cuts238=true := by decide +kernel
theorem derivedNumericRowProof238 : rootRowOK 238 cuts238=true :=
  (fast_root_rows_eq 238 cuts238) ▸ fastNumericRowProof238
def fastNumericRow238 : CheckedRow := ⟨certified238,derivedNumericRowProof238⟩
end Recovery1155
