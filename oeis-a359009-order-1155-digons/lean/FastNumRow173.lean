import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow173
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof173 : fastRootRowOK 173 cuts173=true := by decide +kernel
theorem derivedNumericRowProof173 : rootRowOK 173 cuts173=true :=
  (fast_root_rows_eq 173 cuts173) ▸ fastNumericRowProof173
def fastNumericRow173 : CheckedRow := ⟨certified173,derivedNumericRowProof173⟩
end Recovery1155
