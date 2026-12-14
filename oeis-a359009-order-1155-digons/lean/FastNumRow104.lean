import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow104
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof104 : fastRootRowOK 104 cuts104=true := by decide +kernel
theorem derivedNumericRowProof104 : rootRowOK 104 cuts104=true :=
  (fast_root_rows_eq 104 cuts104) ▸ fastNumericRowProof104
def fastNumericRow104 : CheckedRow := ⟨certified104,derivedNumericRowProof104⟩
end Recovery1155
