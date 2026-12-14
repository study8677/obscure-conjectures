import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow186
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof186 : fastRootRowOK 186 cuts186=true := by decide +kernel
theorem derivedNumericRowProof186 : rootRowOK 186 cuts186=true :=
  (fast_root_rows_eq 186 cuts186) ▸ fastNumericRowProof186
def fastNumericRow186 : CheckedRow := ⟨certified186,derivedNumericRowProof186⟩
end Recovery1155
