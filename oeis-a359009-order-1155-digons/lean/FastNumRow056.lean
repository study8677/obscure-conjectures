import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow056
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof056 : fastRootRowOK 56 cuts056=true := by decide +kernel
theorem derivedNumericRowProof056 : rootRowOK 56 cuts056=true :=
  (fast_root_rows_eq 56 cuts056) ▸ fastNumericRowProof056
def fastNumericRow056 : CheckedRow := ⟨certified056,derivedNumericRowProof056⟩
end Recovery1155
