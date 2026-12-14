import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow364
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof364 : fastRootRowOK 364 cuts364=true := by decide +kernel
theorem derivedNumericRowProof364 : rootRowOK 364 cuts364=true :=
  (fast_root_rows_eq 364 cuts364) ▸ fastNumericRowProof364
def fastNumericRow364 : CheckedRow := ⟨certified364,derivedNumericRowProof364⟩
end Recovery1155
