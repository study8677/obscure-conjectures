import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow230
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof230 : fastRootRowOK 230 cuts230=true := by decide +kernel
theorem derivedNumericRowProof230 : rootRowOK 230 cuts230=true :=
  (fast_root_rows_eq 230 cuts230) ▸ fastNumericRowProof230
def fastNumericRow230 : CheckedRow := ⟨certified230,derivedNumericRowProof230⟩
end Recovery1155
