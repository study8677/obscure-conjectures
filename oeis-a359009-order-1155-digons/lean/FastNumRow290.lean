import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow290
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof290 : fastRootRowOK 290 cuts290=true := by decide +kernel
theorem derivedNumericRowProof290 : rootRowOK 290 cuts290=true :=
  (fast_root_rows_eq 290 cuts290) ▸ fastNumericRowProof290
def fastNumericRow290 : CheckedRow := ⟨certified290,derivedNumericRowProof290⟩
end Recovery1155
