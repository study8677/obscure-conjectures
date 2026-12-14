import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow540
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof540 : fastRootRowOK 540 cuts540=true := by decide +kernel
theorem derivedNumericRowProof540 : rootRowOK 540 cuts540=true :=
  (fast_root_rows_eq 540 cuts540) ▸ fastNumericRowProof540
def fastNumericRow540 : CheckedRow := ⟨certified540,derivedNumericRowProof540⟩
end Recovery1155
