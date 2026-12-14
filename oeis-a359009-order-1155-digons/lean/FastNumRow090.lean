import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow090
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof090 : fastRootRowOK 90 cuts090=true := by decide +kernel
theorem derivedNumericRowProof090 : rootRowOK 90 cuts090=true :=
  (fast_root_rows_eq 90 cuts090) ▸ fastNumericRowProof090
def fastNumericRow090 : CheckedRow := ⟨certified090,derivedNumericRowProof090⟩
end Recovery1155
