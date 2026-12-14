import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow200
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof200 : fastRootRowOK 200 cuts200=true := by decide +kernel
theorem derivedNumericRowProof200 : rootRowOK 200 cuts200=true :=
  (fast_root_rows_eq 200 cuts200) ▸ fastNumericRowProof200
def fastNumericRow200 : CheckedRow := ⟨certified200,derivedNumericRowProof200⟩
end Recovery1155
