import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow297
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof297 : fastRootRowOK 297 cuts297=true := by decide +kernel
theorem derivedNumericRowProof297 : rootRowOK 297 cuts297=true :=
  (fast_root_rows_eq 297 cuts297) ▸ fastNumericRowProof297
def fastNumericRow297 : CheckedRow := ⟨certified297,derivedNumericRowProof297⟩
end Recovery1155
