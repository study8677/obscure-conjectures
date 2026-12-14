import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow042
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof042 : fastRootRowOK 42 cuts042=true := by decide +kernel
theorem derivedNumericRowProof042 : rootRowOK 42 cuts042=true :=
  (fast_root_rows_eq 42 cuts042) ▸ fastNumericRowProof042
def fastNumericRow042 : CheckedRow := ⟨certified042,derivedNumericRowProof042⟩
end Recovery1155
