import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow435
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof435 : fastRootRowOK 435 cuts435=true := by decide +kernel
theorem derivedNumericRowProof435 : rootRowOK 435 cuts435=true :=
  (fast_root_rows_eq 435 cuts435) ▸ fastNumericRowProof435
def fastNumericRow435 : CheckedRow := ⟨certified435,derivedNumericRowProof435⟩
end Recovery1155
