import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow080
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof080 : fastRootRowOK 80 cuts080=true := by decide +kernel
theorem derivedNumericRowProof080 : rootRowOK 80 cuts080=true :=
  (fast_root_rows_eq 80 cuts080) ▸ fastNumericRowProof080
def fastNumericRow080 : CheckedRow := ⟨certified080,derivedNumericRowProof080⟩
end Recovery1155
