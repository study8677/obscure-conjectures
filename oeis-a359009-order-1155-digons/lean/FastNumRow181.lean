import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow181
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof181 : fastRootRowOK 181 cuts181=true := by decide +kernel
theorem derivedNumericRowProof181 : rootRowOK 181 cuts181=true :=
  (fast_root_rows_eq 181 cuts181) ▸ fastNumericRowProof181
def fastNumericRow181 : CheckedRow := ⟨certified181,derivedNumericRowProof181⟩
end Recovery1155
