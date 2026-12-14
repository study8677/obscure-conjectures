import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow116
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof116 : fastRootRowOK 116 cuts116=true := by decide +kernel
theorem derivedNumericRowProof116 : rootRowOK 116 cuts116=true :=
  (fast_root_rows_eq 116 cuts116) ▸ fastNumericRowProof116
def fastNumericRow116 : CheckedRow := ⟨certified116,derivedNumericRowProof116⟩
end Recovery1155
