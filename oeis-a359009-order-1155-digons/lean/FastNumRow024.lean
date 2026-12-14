import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow024
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof024 : fastRootRowOK 24 cuts024=true := by decide +kernel
theorem derivedNumericRowProof024 : rootRowOK 24 cuts024=true :=
  (fast_root_rows_eq 24 cuts024) ▸ fastNumericRowProof024
def fastNumericRow024 : CheckedRow := ⟨certified024,derivedNumericRowProof024⟩
end Recovery1155
