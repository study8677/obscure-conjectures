import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow336
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof336 : fastRootRowOK 336 cuts336=true := by decide +kernel
theorem derivedNumericRowProof336 : rootRowOK 336 cuts336=true :=
  (fast_root_rows_eq 336 cuts336) ▸ fastNumericRowProof336
def fastNumericRow336 : CheckedRow := ⟨certified336,derivedNumericRowProof336⟩
end Recovery1155
