import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow465
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof465 : fastRootRowOK 465 cuts465=true := by decide +kernel
theorem derivedNumericRowProof465 : rootRowOK 465 cuts465=true :=
  (fast_root_rows_eq 465 cuts465) ▸ fastNumericRowProof465
def fastNumericRow465 : CheckedRow := ⟨certified465,derivedNumericRowProof465⟩
end Recovery1155
