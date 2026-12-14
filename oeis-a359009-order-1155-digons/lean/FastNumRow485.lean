import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow485
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof485 : fastRootRowOK 485 cuts485=true := by decide +kernel
theorem derivedNumericRowProof485 : rootRowOK 485 cuts485=true :=
  (fast_root_rows_eq 485 cuts485) ▸ fastNumericRowProof485
def fastNumericRow485 : CheckedRow := ⟨certified485,derivedNumericRowProof485⟩
end Recovery1155
