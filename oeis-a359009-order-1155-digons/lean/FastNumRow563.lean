import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow563
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof563 : fastRootRowOK 563 cuts563=true := by decide +kernel
theorem derivedNumericRowProof563 : rootRowOK 563 cuts563=true :=
  (fast_root_rows_eq 563 cuts563) ▸ fastNumericRowProof563
def fastNumericRow563 : CheckedRow := ⟨certified563,derivedNumericRowProof563⟩
end Recovery1155
