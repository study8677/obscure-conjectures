import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow314
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof314 : fastRootRowOK 314 cuts314=true := by decide +kernel
theorem derivedNumericRowProof314 : rootRowOK 314 cuts314=true :=
  (fast_root_rows_eq 314 cuts314) ▸ fastNumericRowProof314
def fastNumericRow314 : CheckedRow := ⟨certified314,derivedNumericRowProof314⟩
end Recovery1155
