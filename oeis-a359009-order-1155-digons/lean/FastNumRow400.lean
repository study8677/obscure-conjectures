import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow400
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof400 : fastRootRowOK 400 cuts400=true := by decide +kernel
theorem derivedNumericRowProof400 : rootRowOK 400 cuts400=true :=
  (fast_root_rows_eq 400 cuts400) ▸ fastNumericRowProof400
def fastNumericRow400 : CheckedRow := ⟨certified400,derivedNumericRowProof400⟩
end Recovery1155
