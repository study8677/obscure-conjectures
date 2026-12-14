import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow362
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof362 : fastRootRowOK 362 cuts362=true := by decide +kernel
theorem derivedNumericRowProof362 : rootRowOK 362 cuts362=true :=
  (fast_root_rows_eq 362 cuts362) ▸ fastNumericRowProof362
def fastNumericRow362 : CheckedRow := ⟨certified362,derivedNumericRowProof362⟩
end Recovery1155
