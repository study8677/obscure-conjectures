import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow424
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof424 : fastRootRowOK 424 cuts424=true := by decide +kernel
theorem derivedNumericRowProof424 : rootRowOK 424 cuts424=true :=
  (fast_root_rows_eq 424 cuts424) ▸ fastNumericRowProof424
def fastNumericRow424 : CheckedRow := ⟨certified424,derivedNumericRowProof424⟩
end Recovery1155
