import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow412
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof412 : fastRootRowOK 412 cuts412=true := by decide +kernel
theorem derivedNumericRowProof412 : rootRowOK 412 cuts412=true :=
  (fast_root_rows_eq 412 cuts412) ▸ fastNumericRowProof412
def fastNumericRow412 : CheckedRow := ⟨certified412,derivedNumericRowProof412⟩
end Recovery1155
