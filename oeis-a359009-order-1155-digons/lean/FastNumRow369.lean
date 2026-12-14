import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow369
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof369 : fastRootRowOK 369 cuts369=true := by decide +kernel
theorem derivedNumericRowProof369 : rootRowOK 369 cuts369=true :=
  (fast_root_rows_eq 369 cuts369) ▸ fastNumericRowProof369
def fastNumericRow369 : CheckedRow := ⟨certified369,derivedNumericRowProof369⟩
end Recovery1155
