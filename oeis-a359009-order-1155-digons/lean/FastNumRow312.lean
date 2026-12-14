import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow312
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof312 : fastRootRowOK 312 cuts312=true := by decide +kernel
theorem derivedNumericRowProof312 : rootRowOK 312 cuts312=true :=
  (fast_root_rows_eq 312 cuts312) ▸ fastNumericRowProof312
def fastNumericRow312 : CheckedRow := ⟨certified312,derivedNumericRowProof312⟩
end Recovery1155
