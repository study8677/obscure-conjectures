import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow360
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof360 : fastRootRowOK 360 cuts360=true := by decide +kernel
theorem derivedNumericRowProof360 : rootRowOK 360 cuts360=true :=
  (fast_root_rows_eq 360 cuts360) ▸ fastNumericRowProof360
def fastNumericRow360 : CheckedRow := ⟨certified360,derivedNumericRowProof360⟩
end Recovery1155
