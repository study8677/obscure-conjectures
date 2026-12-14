import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow255
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof255 : fastRootRowOK 255 cuts255=true := by decide +kernel
theorem derivedNumericRowProof255 : rootRowOK 255 cuts255=true :=
  (fast_root_rows_eq 255 cuts255) ▸ fastNumericRowProof255
def fastNumericRow255 : CheckedRow := ⟨certified255,derivedNumericRowProof255⟩
end Recovery1155
