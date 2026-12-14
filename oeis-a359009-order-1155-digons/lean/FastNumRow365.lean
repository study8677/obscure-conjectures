import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow365
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof365 : fastRootRowOK 365 cuts365=true := by decide +kernel
theorem derivedNumericRowProof365 : rootRowOK 365 cuts365=true :=
  (fast_root_rows_eq 365 cuts365) ▸ fastNumericRowProof365
def fastNumericRow365 : CheckedRow := ⟨certified365,derivedNumericRowProof365⟩
end Recovery1155
