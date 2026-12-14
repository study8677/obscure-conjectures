import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow237
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof237 : fastRootRowOK 237 cuts237=true := by decide +kernel
theorem derivedNumericRowProof237 : rootRowOK 237 cuts237=true :=
  (fast_root_rows_eq 237 cuts237) ▸ fastNumericRowProof237
def fastNumericRow237 : CheckedRow := ⟨certified237,derivedNumericRowProof237⟩
end Recovery1155
