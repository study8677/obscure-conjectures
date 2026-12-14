import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow123
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof123 : fastRootRowOK 123 cuts123=true := by decide +kernel
theorem derivedNumericRowProof123 : rootRowOK 123 cuts123=true :=
  (fast_root_rows_eq 123 cuts123) ▸ fastNumericRowProof123
def fastNumericRow123 : CheckedRow := ⟨certified123,derivedNumericRowProof123⟩
end Recovery1155
