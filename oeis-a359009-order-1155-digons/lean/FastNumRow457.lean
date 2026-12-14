import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow457
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof457 : fastRootRowOK 457 cuts457=true := by decide +kernel
theorem derivedNumericRowProof457 : rootRowOK 457 cuts457=true :=
  (fast_root_rows_eq 457 cuts457) ▸ fastNumericRowProof457
def fastNumericRow457 : CheckedRow := ⟨certified457,derivedNumericRowProof457⟩
end Recovery1155
