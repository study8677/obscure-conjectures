import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow385
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof385 : fastRootRowOK 385 cuts385=true := by decide +kernel
theorem derivedNumericRowProof385 : rootRowOK 385 cuts385=true :=
  (fast_root_rows_eq 385 cuts385) ▸ fastNumericRowProof385
def fastNumericRow385 : CheckedRow := ⟨certified385,derivedNumericRowProof385⟩
end Recovery1155
