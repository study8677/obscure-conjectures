import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow094
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof094 : fastRootRowOK 94 cuts094=true := by decide +kernel
theorem derivedNumericRowProof094 : rootRowOK 94 cuts094=true :=
  (fast_root_rows_eq 94 cuts094) ▸ fastNumericRowProof094
def fastNumericRow094 : CheckedRow := ⟨certified094,derivedNumericRowProof094⟩
end Recovery1155
