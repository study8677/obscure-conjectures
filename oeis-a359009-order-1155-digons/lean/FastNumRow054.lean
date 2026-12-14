import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow054
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof054 : fastRootRowOK 54 cuts054=true := by decide +kernel
theorem derivedNumericRowProof054 : rootRowOK 54 cuts054=true :=
  (fast_root_rows_eq 54 cuts054) ▸ fastNumericRowProof054
def fastNumericRow054 : CheckedRow := ⟨certified054,derivedNumericRowProof054⟩
end Recovery1155
