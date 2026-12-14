import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow541
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof541 : fastRootRowOK 541 cuts541=true := by decide +kernel
theorem derivedNumericRowProof541 : rootRowOK 541 cuts541=true :=
  (fast_root_rows_eq 541 cuts541) ▸ fastNumericRowProof541
def fastNumericRow541 : CheckedRow := ⟨certified541,derivedNumericRowProof541⟩
end Recovery1155
