import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow560
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof560 : fastRootRowOK 560 cuts560=true := by decide +kernel
theorem derivedNumericRowProof560 : rootRowOK 560 cuts560=true :=
  (fast_root_rows_eq 560 cuts560) ▸ fastNumericRowProof560
def fastNumericRow560 : CheckedRow := ⟨certified560,derivedNumericRowProof560⟩
end Recovery1155
