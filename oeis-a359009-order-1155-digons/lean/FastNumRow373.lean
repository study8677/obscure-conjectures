import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow373
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof373 : fastRootRowOK 373 cuts373=true := by decide +kernel
theorem derivedNumericRowProof373 : rootRowOK 373 cuts373=true :=
  (fast_root_rows_eq 373 cuts373) ▸ fastNumericRowProof373
def fastNumericRow373 : CheckedRow := ⟨certified373,derivedNumericRowProof373⟩
end Recovery1155
