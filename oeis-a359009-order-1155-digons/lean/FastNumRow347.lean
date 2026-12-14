import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow347
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof347 : fastRootRowOK 347 cuts347=true := by decide +kernel
theorem derivedNumericRowProof347 : rootRowOK 347 cuts347=true :=
  (fast_root_rows_eq 347 cuts347) ▸ fastNumericRowProof347
def fastNumericRow347 : CheckedRow := ⟨certified347,derivedNumericRowProof347⟩
end Recovery1155
