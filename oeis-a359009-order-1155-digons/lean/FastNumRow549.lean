import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow549
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof549 : fastRootRowOK 549 cuts549=true := by decide +kernel
theorem derivedNumericRowProof549 : rootRowOK 549 cuts549=true :=
  (fast_root_rows_eq 549 cuts549) ▸ fastNumericRowProof549
def fastNumericRow549 : CheckedRow := ⟨certified549,derivedNumericRowProof549⟩
end Recovery1155
