import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow315
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof315 : fastRootRowOK 315 cuts315=true := by decide +kernel
theorem derivedNumericRowProof315 : rootRowOK 315 cuts315=true :=
  (fast_root_rows_eq 315 cuts315) ▸ fastNumericRowProof315
def fastNumericRow315 : CheckedRow := ⟨certified315,derivedNumericRowProof315⟩
end Recovery1155
