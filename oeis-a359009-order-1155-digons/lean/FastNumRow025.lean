import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow025
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof025 : fastRootRowOK 25 cuts025=true := by decide +kernel
theorem derivedNumericRowProof025 : rootRowOK 25 cuts025=true :=
  (fast_root_rows_eq 25 cuts025) ▸ fastNumericRowProof025
def fastNumericRow025 : CheckedRow := ⟨certified025,derivedNumericRowProof025⟩
end Recovery1155
