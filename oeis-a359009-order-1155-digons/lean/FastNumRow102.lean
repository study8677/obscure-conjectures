import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow102
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof102 : fastRootRowOK 102 cuts102=true := by decide +kernel
theorem derivedNumericRowProof102 : rootRowOK 102 cuts102=true :=
  (fast_root_rows_eq 102 cuts102) ▸ fastNumericRowProof102
def fastNumericRow102 : CheckedRow := ⟨certified102,derivedNumericRowProof102⟩
end Recovery1155
