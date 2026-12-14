import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow051
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof051 : fastRootRowOK 51 cuts051=true := by decide +kernel
theorem derivedNumericRowProof051 : rootRowOK 51 cuts051=true :=
  (fast_root_rows_eq 51 cuts051) ▸ fastNumericRowProof051
def fastNumericRow051 : CheckedRow := ⟨certified051,derivedNumericRowProof051⟩
end Recovery1155
