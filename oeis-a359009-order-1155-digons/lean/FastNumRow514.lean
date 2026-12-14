import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow514
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof514 : fastRootRowOK 514 cuts514=true := by decide +kernel
theorem derivedNumericRowProof514 : rootRowOK 514 cuts514=true :=
  (fast_root_rows_eq 514 cuts514) ▸ fastNumericRowProof514
def fastNumericRow514 : CheckedRow := ⟨certified514,derivedNumericRowProof514⟩
end Recovery1155
