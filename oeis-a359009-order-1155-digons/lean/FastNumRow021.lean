import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow021
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof021 : fastRootRowOK 21 cuts021=true := by decide +kernel
theorem derivedNumericRowProof021 : rootRowOK 21 cuts021=true :=
  (fast_root_rows_eq 21 cuts021) ▸ fastNumericRowProof021
def fastNumericRow021 : CheckedRow := ⟨certified021,derivedNumericRowProof021⟩
end Recovery1155
