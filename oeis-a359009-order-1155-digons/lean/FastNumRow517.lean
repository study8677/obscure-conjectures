import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow517
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof517 : fastRootRowOK 517 cuts517=true := by decide +kernel
theorem derivedNumericRowProof517 : rootRowOK 517 cuts517=true :=
  (fast_root_rows_eq 517 cuts517) ▸ fastNumericRowProof517
def fastNumericRow517 : CheckedRow := ⟨certified517,derivedNumericRowProof517⟩
end Recovery1155
