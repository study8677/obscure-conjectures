import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow152
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof152 : fastRootRowOK 152 cuts152=true := by decide +kernel
theorem derivedNumericRowProof152 : rootRowOK 152 cuts152=true :=
  (fast_root_rows_eq 152 cuts152) ▸ fastNumericRowProof152
def fastNumericRow152 : CheckedRow := ⟨certified152,derivedNumericRowProof152⟩
end Recovery1155
