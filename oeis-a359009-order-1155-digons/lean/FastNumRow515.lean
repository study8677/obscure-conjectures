import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow515
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof515 : fastRootRowOK 515 cuts515=true := by decide +kernel
theorem derivedNumericRowProof515 : rootRowOK 515 cuts515=true :=
  (fast_root_rows_eq 515 cuts515) ▸ fastNumericRowProof515
def fastNumericRow515 : CheckedRow := ⟨certified515,derivedNumericRowProof515⟩
end Recovery1155
