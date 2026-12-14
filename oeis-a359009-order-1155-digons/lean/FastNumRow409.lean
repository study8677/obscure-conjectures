import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow409
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof409 : fastRootRowOK 409 cuts409=true := by decide +kernel
theorem derivedNumericRowProof409 : rootRowOK 409 cuts409=true :=
  (fast_root_rows_eq 409 cuts409) ▸ fastNumericRowProof409
def fastNumericRow409 : CheckedRow := ⟨certified409,derivedNumericRowProof409⟩
end Recovery1155
