import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow480
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof480 : fastRootRowOK 480 cuts480=true := by decide +kernel
theorem derivedNumericRowProof480 : rootRowOK 480 cuts480=true :=
  (fast_root_rows_eq 480 cuts480) ▸ fastNumericRowProof480
def fastNumericRow480 : CheckedRow := ⟨certified480,derivedNumericRowProof480⟩
end Recovery1155
