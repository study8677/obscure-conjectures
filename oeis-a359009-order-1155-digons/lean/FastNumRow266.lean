import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow266
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof266 : fastRootRowOK 266 cuts266=true := by decide +kernel
theorem derivedNumericRowProof266 : rootRowOK 266 cuts266=true :=
  (fast_root_rows_eq 266 cuts266) ▸ fastNumericRowProof266
def fastNumericRow266 : CheckedRow := ⟨certified266,derivedNumericRowProof266⟩
end Recovery1155
