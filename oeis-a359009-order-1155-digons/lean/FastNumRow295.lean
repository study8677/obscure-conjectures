import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow295
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof295 : fastRootRowOK 295 cuts295=true := by decide +kernel
theorem derivedNumericRowProof295 : rootRowOK 295 cuts295=true :=
  (fast_root_rows_eq 295 cuts295) ▸ fastNumericRowProof295
def fastNumericRow295 : CheckedRow := ⟨certified295,derivedNumericRowProof295⟩
end Recovery1155
