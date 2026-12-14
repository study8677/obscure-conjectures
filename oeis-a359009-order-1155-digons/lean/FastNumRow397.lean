import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow397
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof397 : fastRootRowOK 397 cuts397=true := by decide +kernel
theorem derivedNumericRowProof397 : rootRowOK 397 cuts397=true :=
  (fast_root_rows_eq 397 cuts397) ▸ fastNumericRowProof397
def fastNumericRow397 : CheckedRow := ⟨certified397,derivedNumericRowProof397⟩
end Recovery1155
