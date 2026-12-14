import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow130
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof130 : fastRootRowOK 130 cuts130=true := by decide +kernel
theorem derivedNumericRowProof130 : rootRowOK 130 cuts130=true :=
  (fast_root_rows_eq 130 cuts130) ▸ fastNumericRowProof130
def fastNumericRow130 : CheckedRow := ⟨certified130,derivedNumericRowProof130⟩
end Recovery1155
