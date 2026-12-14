import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow268
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof268 : fastRootRowOK 268 cuts268=true := by decide +kernel
theorem derivedNumericRowProof268 : rootRowOK 268 cuts268=true :=
  (fast_root_rows_eq 268 cuts268) ▸ fastNumericRowProof268
def fastNumericRow268 : CheckedRow := ⟨certified268,derivedNumericRowProof268⟩
end Recovery1155
