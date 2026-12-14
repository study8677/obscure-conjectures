import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow502
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof502 : fastRootRowOK 502 cuts502=true := by decide +kernel
theorem derivedNumericRowProof502 : rootRowOK 502 cuts502=true :=
  (fast_root_rows_eq 502 cuts502) ▸ fastNumericRowProof502
def fastNumericRow502 : CheckedRow := ⟨certified502,derivedNumericRowProof502⟩
end Recovery1155
