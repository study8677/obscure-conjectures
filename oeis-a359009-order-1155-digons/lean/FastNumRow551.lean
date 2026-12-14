import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow551
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof551 : fastRootRowOK 551 cuts551=true := by decide +kernel
theorem derivedNumericRowProof551 : rootRowOK 551 cuts551=true :=
  (fast_root_rows_eq 551 cuts551) ▸ fastNumericRowProof551
def fastNumericRow551 : CheckedRow := ⟨certified551,derivedNumericRowProof551⟩
end Recovery1155
