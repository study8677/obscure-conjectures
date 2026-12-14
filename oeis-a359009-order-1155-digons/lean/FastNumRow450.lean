import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow450
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof450 : fastRootRowOK 450 cuts450=true := by decide +kernel
theorem derivedNumericRowProof450 : rootRowOK 450 cuts450=true :=
  (fast_root_rows_eq 450 cuts450) ▸ fastNumericRowProof450
def fastNumericRow450 : CheckedRow := ⟨certified450,derivedNumericRowProof450⟩
end Recovery1155
