import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow294
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof294 : fastRootRowOK 294 cuts294=true := by decide +kernel
theorem derivedNumericRowProof294 : rootRowOK 294 cuts294=true :=
  (fast_root_rows_eq 294 cuts294) ▸ fastNumericRowProof294
def fastNumericRow294 : CheckedRow := ⟨certified294,derivedNumericRowProof294⟩
end Recovery1155
