import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow256
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof256 : fastRootRowOK 256 cuts256=true := by decide +kernel
theorem derivedNumericRowProof256 : rootRowOK 256 cuts256=true :=
  (fast_root_rows_eq 256 cuts256) ▸ fastNumericRowProof256
def fastNumericRow256 : CheckedRow := ⟨certified256,derivedNumericRowProof256⟩
end Recovery1155
