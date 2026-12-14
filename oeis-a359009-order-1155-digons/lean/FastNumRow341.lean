import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow341
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof341 : fastRootRowOK 341 cuts341=true := by decide +kernel
theorem derivedNumericRowProof341 : rootRowOK 341 cuts341=true :=
  (fast_root_rows_eq 341 cuts341) ▸ fastNumericRowProof341
def fastNumericRow341 : CheckedRow := ⟨certified341,derivedNumericRowProof341⟩
end Recovery1155
