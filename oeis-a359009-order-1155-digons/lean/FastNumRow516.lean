import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow516
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof516 : fastRootRowOK 516 cuts516=true := by decide +kernel
theorem derivedNumericRowProof516 : rootRowOK 516 cuts516=true :=
  (fast_root_rows_eq 516 cuts516) ▸ fastNumericRowProof516
def fastNumericRow516 : CheckedRow := ⟨certified516,derivedNumericRowProof516⟩
end Recovery1155
