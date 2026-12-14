import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow254
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof254 : fastRootRowOK 254 cuts254=true := by decide +kernel
theorem derivedNumericRowProof254 : rootRowOK 254 cuts254=true :=
  (fast_root_rows_eq 254 cuts254) ▸ fastNumericRowProof254
def fastNumericRow254 : CheckedRow := ⟨certified254,derivedNumericRowProof254⟩
end Recovery1155
