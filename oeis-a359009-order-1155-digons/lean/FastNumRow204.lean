import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow204
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof204 : fastRootRowOK 204 cuts204=true := by decide +kernel
theorem derivedNumericRowProof204 : rootRowOK 204 cuts204=true :=
  (fast_root_rows_eq 204 cuts204) ▸ fastNumericRowProof204
def fastNumericRow204 : CheckedRow := ⟨certified204,derivedNumericRowProof204⟩
end Recovery1155
