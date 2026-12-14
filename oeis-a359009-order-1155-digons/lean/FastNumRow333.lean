import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow333
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof333 : fastRootRowOK 333 cuts333=true := by decide +kernel
theorem derivedNumericRowProof333 : rootRowOK 333 cuts333=true :=
  (fast_root_rows_eq 333 cuts333) ▸ fastNumericRowProof333
def fastNumericRow333 : CheckedRow := ⟨certified333,derivedNumericRowProof333⟩
end Recovery1155
