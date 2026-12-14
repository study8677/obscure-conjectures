import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow489
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof489 : fastRootRowOK 489 cuts489=true := by decide +kernel
theorem derivedNumericRowProof489 : rootRowOK 489 cuts489=true :=
  (fast_root_rows_eq 489 cuts489) ▸ fastNumericRowProof489
def fastNumericRow489 : CheckedRow := ⟨certified489,derivedNumericRowProof489⟩
end Recovery1155
