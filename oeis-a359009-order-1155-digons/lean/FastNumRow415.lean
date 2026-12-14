import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow415
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof415 : fastRootRowOK 415 cuts415=true := by decide +kernel
theorem derivedNumericRowProof415 : rootRowOK 415 cuts415=true :=
  (fast_root_rows_eq 415 cuts415) ▸ fastNumericRowProof415
def fastNumericRow415 : CheckedRow := ⟨certified415,derivedNumericRowProof415⟩
end Recovery1155
