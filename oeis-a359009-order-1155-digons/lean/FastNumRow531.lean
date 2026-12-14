import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow531
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof531 : fastRootRowOK 531 cuts531=true := by decide +kernel
theorem derivedNumericRowProof531 : rootRowOK 531 cuts531=true :=
  (fast_root_rows_eq 531 cuts531) ▸ fastNumericRowProof531
def fastNumericRow531 : CheckedRow := ⟨certified531,derivedNumericRowProof531⟩
end Recovery1155
