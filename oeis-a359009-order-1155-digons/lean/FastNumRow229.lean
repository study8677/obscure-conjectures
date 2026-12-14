import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow229
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof229 : fastRootRowOK 229 cuts229=true := by decide +kernel
theorem derivedNumericRowProof229 : rootRowOK 229 cuts229=true :=
  (fast_root_rows_eq 229 cuts229) ▸ fastNumericRowProof229
def fastNumericRow229 : CheckedRow := ⟨certified229,derivedNumericRowProof229⟩
end Recovery1155
