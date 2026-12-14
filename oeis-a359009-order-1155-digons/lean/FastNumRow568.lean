import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow568
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof568 : fastRootRowOK 568 cuts568=true := by decide +kernel
theorem derivedNumericRowProof568 : rootRowOK 568 cuts568=true :=
  (fast_root_rows_eq 568 cuts568) ▸ fastNumericRowProof568
def fastNumericRow568 : CheckedRow := ⟨certified568,derivedNumericRowProof568⟩
end Recovery1155
