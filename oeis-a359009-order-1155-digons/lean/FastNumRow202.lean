import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow202
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof202 : fastRootRowOK 202 cuts202=true := by decide +kernel
theorem derivedNumericRowProof202 : rootRowOK 202 cuts202=true :=
  (fast_root_rows_eq 202 cuts202) ▸ fastNumericRowProof202
def fastNumericRow202 : CheckedRow := ⟨certified202,derivedNumericRowProof202⟩
end Recovery1155
