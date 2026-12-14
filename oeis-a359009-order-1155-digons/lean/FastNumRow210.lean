import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow210
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof210 : fastRootRowOK 210 cuts210=true := by decide +kernel
theorem derivedNumericRowProof210 : rootRowOK 210 cuts210=true :=
  (fast_root_rows_eq 210 cuts210) ▸ fastNumericRowProof210
def fastNumericRow210 : CheckedRow := ⟨certified210,derivedNumericRowProof210⟩
end Recovery1155
