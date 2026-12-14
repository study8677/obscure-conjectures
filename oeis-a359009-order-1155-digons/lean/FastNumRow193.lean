import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow193
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof193 : fastRootRowOK 193 cuts193=true := by decide +kernel
theorem derivedNumericRowProof193 : rootRowOK 193 cuts193=true :=
  (fast_root_rows_eq 193 cuts193) ▸ fastNumericRowProof193
def fastNumericRow193 : CheckedRow := ⟨certified193,derivedNumericRowProof193⟩
end Recovery1155
