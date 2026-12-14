import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow037
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof037 : fastRootRowOK 37 cuts037=true := by decide +kernel
theorem derivedNumericRowProof037 : rootRowOK 37 cuts037=true :=
  (fast_root_rows_eq 37 cuts037) ▸ fastNumericRowProof037
def fastNumericRow037 : CheckedRow := ⟨certified037,derivedNumericRowProof037⟩
end Recovery1155
