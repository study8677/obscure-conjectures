import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow178
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof178 : fastRootRowOK 178 cuts178=true := by decide +kernel
theorem derivedNumericRowProof178 : rootRowOK 178 cuts178=true :=
  (fast_root_rows_eq 178 cuts178) ▸ fastNumericRowProof178
def fastNumericRow178 : CheckedRow := ⟨certified178,derivedNumericRowProof178⟩
end Recovery1155
