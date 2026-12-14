import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow453
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof453 : fastRootRowOK 453 cuts453=true := by decide +kernel
theorem derivedNumericRowProof453 : rootRowOK 453 cuts453=true :=
  (fast_root_rows_eq 453 cuts453) ▸ fastNumericRowProof453
def fastNumericRow453 : CheckedRow := ⟨certified453,derivedNumericRowProof453⟩
end Recovery1155
