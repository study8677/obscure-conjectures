import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow234
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof234 : fastRootRowOK 234 cuts234=true := by decide +kernel
theorem derivedNumericRowProof234 : rootRowOK 234 cuts234=true :=
  (fast_root_rows_eq 234 cuts234) ▸ fastNumericRowProof234
def fastNumericRow234 : CheckedRow := ⟨certified234,derivedNumericRowProof234⟩
end Recovery1155
