import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow136
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof136 : fastRootRowOK 136 cuts136=true := by decide +kernel
theorem derivedNumericRowProof136 : rootRowOK 136 cuts136=true :=
  (fast_root_rows_eq 136 cuts136) ▸ fastNumericRowProof136
def fastNumericRow136 : CheckedRow := ⟨certified136,derivedNumericRowProof136⟩
end Recovery1155
