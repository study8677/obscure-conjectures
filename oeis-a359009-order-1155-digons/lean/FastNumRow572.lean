import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow572
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof572 : fastRootRowOK 572 cuts572=true := by decide +kernel
theorem derivedNumericRowProof572 : rootRowOK 572 cuts572=true :=
  (fast_root_rows_eq 572 cuts572) ▸ fastNumericRowProof572
def fastNumericRow572 : CheckedRow := ⟨certified572,derivedNumericRowProof572⟩
end Recovery1155
