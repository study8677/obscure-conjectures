import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow083
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof083 : fastRootRowOK 83 cuts083=true := by decide +kernel
theorem derivedNumericRowProof083 : rootRowOK 83 cuts083=true :=
  (fast_root_rows_eq 83 cuts083) ▸ fastNumericRowProof083
def fastNumericRow083 : CheckedRow := ⟨certified083,derivedNumericRowProof083⟩
end Recovery1155
