import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow201
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof201 : fastRootRowOK 201 cuts201=true := by decide +kernel
theorem derivedNumericRowProof201 : rootRowOK 201 cuts201=true :=
  (fast_root_rows_eq 201 cuts201) ▸ fastNumericRowProof201
def fastNumericRow201 : CheckedRow := ⟨certified201,derivedNumericRowProof201⟩
end Recovery1155
