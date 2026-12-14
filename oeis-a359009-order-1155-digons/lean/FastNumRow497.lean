import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow497
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof497 : fastRootRowOK 497 cuts497=true := by decide +kernel
theorem derivedNumericRowProof497 : rootRowOK 497 cuts497=true :=
  (fast_root_rows_eq 497 cuts497) ▸ fastNumericRowProof497
def fastNumericRow497 : CheckedRow := ⟨certified497,derivedNumericRowProof497⟩
end Recovery1155
