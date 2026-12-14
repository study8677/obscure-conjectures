import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow228
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof228 : fastRootRowOK 228 cuts228=true := by decide +kernel
theorem derivedNumericRowProof228 : rootRowOK 228 cuts228=true :=
  (fast_root_rows_eq 228 cuts228) ▸ fastNumericRowProof228
def fastNumericRow228 : CheckedRow := ⟨certified228,derivedNumericRowProof228⟩
end Recovery1155
