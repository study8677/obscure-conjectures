import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow460
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof460 : fastRootRowOK 460 cuts460=true := by decide +kernel
theorem derivedNumericRowProof460 : rootRowOK 460 cuts460=true :=
  (fast_root_rows_eq 460 cuts460) ▸ fastNumericRowProof460
def fastNumericRow460 : CheckedRow := ⟨certified460,derivedNumericRowProof460⟩
end Recovery1155
