import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow498
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof498 : fastRootRowOK 498 cuts498=true := by decide +kernel
theorem derivedNumericRowProof498 : rootRowOK 498 cuts498=true :=
  (fast_root_rows_eq 498 cuts498) ▸ fastNumericRowProof498
def fastNumericRow498 : CheckedRow := ⟨certified498,derivedNumericRowProof498⟩
end Recovery1155
