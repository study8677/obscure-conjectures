import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow370
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof370 : fastRootRowOK 370 cuts370=true := by decide +kernel
theorem derivedNumericRowProof370 : rootRowOK 370 cuts370=true :=
  (fast_root_rows_eq 370 cuts370) ▸ fastNumericRowProof370
def fastNumericRow370 : CheckedRow := ⟨certified370,derivedNumericRowProof370⟩
end Recovery1155
