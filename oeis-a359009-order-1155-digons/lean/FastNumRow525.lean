import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow525
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof525 : fastRootRowOK 525 cuts525=true := by decide +kernel
theorem derivedNumericRowProof525 : rootRowOK 525 cuts525=true :=
  (fast_root_rows_eq 525 cuts525) ▸ fastNumericRowProof525
def fastNumericRow525 : CheckedRow := ⟨certified525,derivedNumericRowProof525⟩
end Recovery1155
