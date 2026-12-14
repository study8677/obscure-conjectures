import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow388
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof388 : fastRootRowOK 388 cuts388=true := by decide +kernel
theorem derivedNumericRowProof388 : rootRowOK 388 cuts388=true :=
  (fast_root_rows_eq 388 cuts388) ▸ fastNumericRowProof388
def fastNumericRow388 : CheckedRow := ⟨certified388,derivedNumericRowProof388⟩
end Recovery1155
