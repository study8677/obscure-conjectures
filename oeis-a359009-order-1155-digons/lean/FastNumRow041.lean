import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow041
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof041 : fastRootRowOK 41 cuts041=true := by decide +kernel
theorem derivedNumericRowProof041 : rootRowOK 41 cuts041=true :=
  (fast_root_rows_eq 41 cuts041) ▸ fastNumericRowProof041
def fastNumericRow041 : CheckedRow := ⟨certified041,derivedNumericRowProof041⟩
end Recovery1155
