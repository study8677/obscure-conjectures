import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow127
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof127 : fastRootRowOK 127 cuts127=true := by decide +kernel
theorem derivedNumericRowProof127 : rootRowOK 127 cuts127=true :=
  (fast_root_rows_eq 127 cuts127) ▸ fastNumericRowProof127
def fastNumericRow127 : CheckedRow := ⟨certified127,derivedNumericRowProof127⟩
end Recovery1155
