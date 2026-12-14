import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow184
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof184 : fastRootRowOK 184 cuts184=true := by decide +kernel
theorem derivedNumericRowProof184 : rootRowOK 184 cuts184=true :=
  (fast_root_rows_eq 184 cuts184) ▸ fastNumericRowProof184
def fastNumericRow184 : CheckedRow := ⟨certified184,derivedNumericRowProof184⟩
end Recovery1155
