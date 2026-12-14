import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow508
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof508 : fastRootRowOK 508 cuts508=true := by decide +kernel
theorem derivedNumericRowProof508 : rootRowOK 508 cuts508=true :=
  (fast_root_rows_eq 508 cuts508) ▸ fastNumericRowProof508
def fastNumericRow508 : CheckedRow := ⟨certified508,derivedNumericRowProof508⟩
end Recovery1155
