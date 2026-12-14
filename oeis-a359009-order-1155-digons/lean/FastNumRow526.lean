import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow526
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof526 : fastRootRowOK 526 cuts526=true := by decide +kernel
theorem derivedNumericRowProof526 : rootRowOK 526 cuts526=true :=
  (fast_root_rows_eq 526 cuts526) ▸ fastNumericRowProof526
def fastNumericRow526 : CheckedRow := ⟨certified526,derivedNumericRowProof526⟩
end Recovery1155
