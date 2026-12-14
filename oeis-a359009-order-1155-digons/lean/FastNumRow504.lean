import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow504
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof504 : fastRootRowOK 504 cuts504=true := by decide +kernel
theorem derivedNumericRowProof504 : rootRowOK 504 cuts504=true :=
  (fast_root_rows_eq 504 cuts504) ▸ fastNumericRowProof504
def fastNumericRow504 : CheckedRow := ⟨certified504,derivedNumericRowProof504⟩
end Recovery1155
