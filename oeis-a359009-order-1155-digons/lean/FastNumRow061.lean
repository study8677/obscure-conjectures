import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow061
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof061 : fastRootRowOK 61 cuts061=true := by decide +kernel
theorem derivedNumericRowProof061 : rootRowOK 61 cuts061=true :=
  (fast_root_rows_eq 61 cuts061) ▸ fastNumericRowProof061
def fastNumericRow061 : CheckedRow := ⟨certified061,derivedNumericRowProof061⟩
end Recovery1155
