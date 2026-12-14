import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow176
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof176 : fastRootRowOK 176 cuts176=true := by decide +kernel
theorem derivedNumericRowProof176 : rootRowOK 176 cuts176=true :=
  (fast_root_rows_eq 176 cuts176) ▸ fastNumericRowProof176
def fastNumericRow176 : CheckedRow := ⟨certified176,derivedNumericRowProof176⟩
end Recovery1155
