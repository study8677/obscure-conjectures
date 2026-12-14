import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow375
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof375 : fastRootRowOK 375 cuts375=true := by decide +kernel
theorem derivedNumericRowProof375 : rootRowOK 375 cuts375=true :=
  (fast_root_rows_eq 375 cuts375) ▸ fastNumericRowProof375
def fastNumericRow375 : CheckedRow := ⟨certified375,derivedNumericRowProof375⟩
end Recovery1155
