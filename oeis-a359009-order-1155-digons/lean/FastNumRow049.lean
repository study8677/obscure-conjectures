import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow049
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof049 : fastRootRowOK 49 cuts049=true := by decide +kernel
theorem derivedNumericRowProof049 : rootRowOK 49 cuts049=true :=
  (fast_root_rows_eq 49 cuts049) ▸ fastNumericRowProof049
def fastNumericRow049 : CheckedRow := ⟨certified049,derivedNumericRowProof049⟩
end Recovery1155
