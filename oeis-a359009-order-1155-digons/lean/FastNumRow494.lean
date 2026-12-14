import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow494
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof494 : fastRootRowOK 494 cuts494=true := by decide +kernel
theorem derivedNumericRowProof494 : rootRowOK 494 cuts494=true :=
  (fast_root_rows_eq 494 cuts494) ▸ fastNumericRowProof494
def fastNumericRow494 : CheckedRow := ⟨certified494,derivedNumericRowProof494⟩
end Recovery1155
