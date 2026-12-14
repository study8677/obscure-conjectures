import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow533
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof533 : fastRootRowOK 533 cuts533=true := by decide +kernel
theorem derivedNumericRowProof533 : rootRowOK 533 cuts533=true :=
  (fast_root_rows_eq 533 cuts533) ▸ fastNumericRowProof533
def fastNumericRow533 : CheckedRow := ⟨certified533,derivedNumericRowProof533⟩
end Recovery1155
