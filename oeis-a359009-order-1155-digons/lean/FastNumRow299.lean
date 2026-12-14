import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow299
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof299 : fastRootRowOK 299 cuts299=true := by decide +kernel
theorem derivedNumericRowProof299 : rootRowOK 299 cuts299=true :=
  (fast_root_rows_eq 299 cuts299) ▸ fastNumericRowProof299
def fastNumericRow299 : CheckedRow := ⟨certified299,derivedNumericRowProof299⟩
end Recovery1155
