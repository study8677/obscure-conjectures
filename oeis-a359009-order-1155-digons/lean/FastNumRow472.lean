import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow472
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof472 : fastRootRowOK 472 cuts472=true := by decide +kernel
theorem derivedNumericRowProof472 : rootRowOK 472 cuts472=true :=
  (fast_root_rows_eq 472 cuts472) ▸ fastNumericRowProof472
def fastNumericRow472 : CheckedRow := ⟨certified472,derivedNumericRowProof472⟩
end Recovery1155
