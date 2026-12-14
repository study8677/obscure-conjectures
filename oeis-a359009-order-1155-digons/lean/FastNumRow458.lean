import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow458
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof458 : fastRootRowOK 458 cuts458=true := by decide +kernel
theorem derivedNumericRowProof458 : rootRowOK 458 cuts458=true :=
  (fast_root_rows_eq 458 cuts458) ▸ fastNumericRowProof458
def fastNumericRow458 : CheckedRow := ⟨certified458,derivedNumericRowProof458⟩
end Recovery1155
