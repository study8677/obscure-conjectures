import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow245
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof245 : fastRootRowOK 245 cuts245=true := by decide +kernel
theorem derivedNumericRowProof245 : rootRowOK 245 cuts245=true :=
  (fast_root_rows_eq 245 cuts245) ▸ fastNumericRowProof245
def fastNumericRow245 : CheckedRow := ⟨certified245,derivedNumericRowProof245⟩
end Recovery1155
