import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow278
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof278 : fastRootRowOK 278 cuts278=true := by decide +kernel
theorem derivedNumericRowProof278 : rootRowOK 278 cuts278=true :=
  (fast_root_rows_eq 278 cuts278) ▸ fastNumericRowProof278
def fastNumericRow278 : CheckedRow := ⟨certified278,derivedNumericRowProof278⟩
end Recovery1155
