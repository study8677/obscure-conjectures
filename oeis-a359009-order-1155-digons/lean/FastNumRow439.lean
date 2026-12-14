import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow439
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof439 : fastRootRowOK 439 cuts439=true := by decide +kernel
theorem derivedNumericRowProof439 : rootRowOK 439 cuts439=true :=
  (fast_root_rows_eq 439 cuts439) ▸ fastNumericRowProof439
def fastNumericRow439 : CheckedRow := ⟨certified439,derivedNumericRowProof439⟩
end Recovery1155
