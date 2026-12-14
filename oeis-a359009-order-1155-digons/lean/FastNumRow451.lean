import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow451
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof451 : fastRootRowOK 451 cuts451=true := by decide +kernel
theorem derivedNumericRowProof451 : rootRowOK 451 cuts451=true :=
  (fast_root_rows_eq 451 cuts451) ▸ fastNumericRowProof451
def fastNumericRow451 : CheckedRow := ⟨certified451,derivedNumericRowProof451⟩
end Recovery1155
