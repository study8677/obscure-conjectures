import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow330
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof330 : fastRootRowOK 330 cuts330=true := by decide +kernel
theorem derivedNumericRowProof330 : rootRowOK 330 cuts330=true :=
  (fast_root_rows_eq 330 cuts330) ▸ fastNumericRowProof330
def fastNumericRow330 : CheckedRow := ⟨certified330,derivedNumericRowProof330⟩
end Recovery1155
