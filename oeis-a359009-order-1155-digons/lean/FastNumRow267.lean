import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow267
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof267 : fastRootRowOK 267 cuts267=true := by decide +kernel
theorem derivedNumericRowProof267 : rootRowOK 267 cuts267=true :=
  (fast_root_rows_eq 267 cuts267) ▸ fastNumericRowProof267
def fastNumericRow267 : CheckedRow := ⟨certified267,derivedNumericRowProof267⟩
end Recovery1155
