import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow356
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof356 : fastRootRowOK 356 cuts356=true := by decide +kernel
theorem derivedNumericRowProof356 : rootRowOK 356 cuts356=true :=
  (fast_root_rows_eq 356 cuts356) ▸ fastNumericRowProof356
def fastNumericRow356 : CheckedRow := ⟨certified356,derivedNumericRowProof356⟩
end Recovery1155
