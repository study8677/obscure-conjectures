import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow383
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof383 : fastRootRowOK 383 cuts383=true := by decide +kernel
theorem derivedNumericRowProof383 : rootRowOK 383 cuts383=true :=
  (fast_root_rows_eq 383 cuts383) ▸ fastNumericRowProof383
def fastNumericRow383 : CheckedRow := ⟨certified383,derivedNumericRowProof383⟩
end Recovery1155
