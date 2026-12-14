import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow389
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof389 : fastRootRowOK 389 cuts389=true := by decide +kernel
theorem derivedNumericRowProof389 : rootRowOK 389 cuts389=true :=
  (fast_root_rows_eq 389 cuts389) ▸ fastNumericRowProof389
def fastNumericRow389 : CheckedRow := ⟨certified389,derivedNumericRowProof389⟩
end Recovery1155
