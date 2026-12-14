import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow326
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof326 : fastRootRowOK 326 cuts326=true := by decide +kernel
theorem derivedNumericRowProof326 : rootRowOK 326 cuts326=true :=
  (fast_root_rows_eq 326 cuts326) ▸ fastNumericRowProof326
def fastNumericRow326 : CheckedRow := ⟨certified326,derivedNumericRowProof326⟩
end Recovery1155
