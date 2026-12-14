import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow524
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof524 : fastRootRowOK 524 cuts524=true := by decide +kernel
theorem derivedNumericRowProof524 : rootRowOK 524 cuts524=true :=
  (fast_root_rows_eq 524 cuts524) ▸ fastNumericRowProof524
def fastNumericRow524 : CheckedRow := ⟨certified524,derivedNumericRowProof524⟩
end Recovery1155
