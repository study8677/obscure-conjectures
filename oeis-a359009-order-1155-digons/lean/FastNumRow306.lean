import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow306
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof306 : fastRootRowOK 306 cuts306=true := by decide +kernel
theorem derivedNumericRowProof306 : rootRowOK 306 cuts306=true :=
  (fast_root_rows_eq 306 cuts306) ▸ fastNumericRowProof306
def fastNumericRow306 : CheckedRow := ⟨certified306,derivedNumericRowProof306⟩
end Recovery1155
