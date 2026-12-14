import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow146
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof146 : fastRootRowOK 146 cuts146=true := by decide +kernel
theorem derivedNumericRowProof146 : rootRowOK 146 cuts146=true :=
  (fast_root_rows_eq 146 cuts146) ▸ fastNumericRowProof146
def fastNumericRow146 : CheckedRow := ⟨certified146,derivedNumericRowProof146⟩
end Recovery1155
