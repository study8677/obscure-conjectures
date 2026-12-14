import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow125
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof125 : fastRootRowOK 125 cuts125=true := by decide +kernel
theorem derivedNumericRowProof125 : rootRowOK 125 cuts125=true :=
  (fast_root_rows_eq 125 cuts125) ▸ fastNumericRowProof125
def fastNumericRow125 : CheckedRow := ⟨certified125,derivedNumericRowProof125⟩
end Recovery1155
