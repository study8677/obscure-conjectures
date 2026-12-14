import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow211
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof211 : fastRootRowOK 211 cuts211=true := by decide +kernel
theorem derivedNumericRowProof211 : rootRowOK 211 cuts211=true :=
  (fast_root_rows_eq 211 cuts211) ▸ fastNumericRowProof211
def fastNumericRow211 : CheckedRow := ⟨certified211,derivedNumericRowProof211⟩
end Recovery1155
