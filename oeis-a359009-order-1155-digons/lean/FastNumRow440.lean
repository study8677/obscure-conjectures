import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow440
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof440 : fastRootRowOK 440 cuts440=true := by decide +kernel
theorem derivedNumericRowProof440 : rootRowOK 440 cuts440=true :=
  (fast_root_rows_eq 440 cuts440) ▸ fastNumericRowProof440
def fastNumericRow440 : CheckedRow := ⟨certified440,derivedNumericRowProof440⟩
end Recovery1155
