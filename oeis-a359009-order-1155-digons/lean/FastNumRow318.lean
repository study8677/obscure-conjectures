import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow318
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof318 : fastRootRowOK 318 cuts318=true := by decide +kernel
theorem derivedNumericRowProof318 : rootRowOK 318 cuts318=true :=
  (fast_root_rows_eq 318 cuts318) ▸ fastNumericRowProof318
def fastNumericRow318 : CheckedRow := ⟨certified318,derivedNumericRowProof318⟩
end Recovery1155
