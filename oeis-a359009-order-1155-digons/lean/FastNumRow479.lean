import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow479
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof479 : fastRootRowOK 479 cuts479=true := by decide +kernel
theorem derivedNumericRowProof479 : rootRowOK 479 cuts479=true :=
  (fast_root_rows_eq 479 cuts479) ▸ fastNumericRowProof479
def fastNumericRow479 : CheckedRow := ⟨certified479,derivedNumericRowProof479⟩
end Recovery1155
