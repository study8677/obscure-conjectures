import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow065
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof065 : fastRootRowOK 65 cuts065=true := by decide +kernel
theorem derivedNumericRowProof065 : rootRowOK 65 cuts065=true :=
  (fast_root_rows_eq 65 cuts065) ▸ fastNumericRowProof065
def fastNumericRow065 : CheckedRow := ⟨certified065,derivedNumericRowProof065⟩
end Recovery1155
