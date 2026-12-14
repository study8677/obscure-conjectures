import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow219
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof219 : fastRootRowOK 219 cuts219=true := by decide +kernel
theorem derivedNumericRowProof219 : rootRowOK 219 cuts219=true :=
  (fast_root_rows_eq 219 cuts219) ▸ fastNumericRowProof219
def fastNumericRow219 : CheckedRow := ⟨certified219,derivedNumericRowProof219⟩
end Recovery1155
