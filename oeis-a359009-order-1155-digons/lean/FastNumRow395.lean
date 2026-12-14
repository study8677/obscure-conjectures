import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow395
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof395 : fastRootRowOK 395 cuts395=true := by decide +kernel
theorem derivedNumericRowProof395 : rootRowOK 395 cuts395=true :=
  (fast_root_rows_eq 395 cuts395) ▸ fastNumericRowProof395
def fastNumericRow395 : CheckedRow := ⟨certified395,derivedNumericRowProof395⟩
end Recovery1155
