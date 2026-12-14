import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow569
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof569 : fastRootRowOK 569 cuts569=true := by decide +kernel
theorem derivedNumericRowProof569 : rootRowOK 569 cuts569=true :=
  (fast_root_rows_eq 569 cuts569) ▸ fastNumericRowProof569
def fastNumericRow569 : CheckedRow := ⟨certified569,derivedNumericRowProof569⟩
end Recovery1155
