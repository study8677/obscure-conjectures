import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow095
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof095 : fastRootRowOK 95 cuts095=true := by decide +kernel
theorem derivedNumericRowProof095 : rootRowOK 95 cuts095=true :=
  (fast_root_rows_eq 95 cuts095) ▸ fastNumericRowProof095
def fastNumericRow095 : CheckedRow := ⟨certified095,derivedNumericRowProof095⟩
end Recovery1155
