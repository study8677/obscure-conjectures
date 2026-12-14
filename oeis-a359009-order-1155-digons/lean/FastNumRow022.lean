import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow022
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof022 : fastRootRowOK 22 cuts022=true := by decide +kernel
theorem derivedNumericRowProof022 : rootRowOK 22 cuts022=true :=
  (fast_root_rows_eq 22 cuts022) ▸ fastNumericRowProof022
def fastNumericRow022 : CheckedRow := ⟨certified022,derivedNumericRowProof022⟩
end Recovery1155
