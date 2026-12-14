import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow303
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof303 : fastRootRowOK 303 cuts303=true := by decide +kernel
theorem derivedNumericRowProof303 : rootRowOK 303 cuts303=true :=
  (fast_root_rows_eq 303 cuts303) ▸ fastNumericRowProof303
def fastNumericRow303 : CheckedRow := ⟨certified303,derivedNumericRowProof303⟩
end Recovery1155
