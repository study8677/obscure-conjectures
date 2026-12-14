import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow455
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof455 : fastRootRowOK 455 cuts455=true := by decide +kernel
theorem derivedNumericRowProof455 : rootRowOK 455 cuts455=true :=
  (fast_root_rows_eq 455 cuts455) ▸ fastNumericRowProof455
def fastNumericRow455 : CheckedRow := ⟨certified455,derivedNumericRowProof455⟩
end Recovery1155
