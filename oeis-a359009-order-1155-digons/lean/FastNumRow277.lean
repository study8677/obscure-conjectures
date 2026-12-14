import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow277
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof277 : fastRootRowOK 277 cuts277=true := by decide +kernel
theorem derivedNumericRowProof277 : rootRowOK 277 cuts277=true :=
  (fast_root_rows_eq 277 cuts277) ▸ fastNumericRowProof277
def fastNumericRow277 : CheckedRow := ⟨certified277,derivedNumericRowProof277⟩
end Recovery1155
