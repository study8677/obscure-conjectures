import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow177
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof177 : fastRootRowOK 177 cuts177=true := by decide +kernel
theorem derivedNumericRowProof177 : rootRowOK 177 cuts177=true :=
  (fast_root_rows_eq 177 cuts177) ▸ fastNumericRowProof177
def fastNumericRow177 : CheckedRow := ⟨certified177,derivedNumericRowProof177⟩
end Recovery1155
