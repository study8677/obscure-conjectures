import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow302
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof302 : fastRootRowOK 302 cuts302=true := by decide +kernel
theorem derivedNumericRowProof302 : rootRowOK 302 cuts302=true :=
  (fast_root_rows_eq 302 cuts302) ▸ fastNumericRowProof302
def fastNumericRow302 : CheckedRow := ⟨certified302,derivedNumericRowProof302⟩
end Recovery1155
