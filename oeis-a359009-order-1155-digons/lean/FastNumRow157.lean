import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow157
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof157 : fastRootRowOK 157 cuts157=true := by decide +kernel
theorem derivedNumericRowProof157 : rootRowOK 157 cuts157=true :=
  (fast_root_rows_eq 157 cuts157) ▸ fastNumericRowProof157
def fastNumericRow157 : CheckedRow := ⟨certified157,derivedNumericRowProof157⟩
end Recovery1155
