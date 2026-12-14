import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow532
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof532 : fastRootRowOK 532 cuts532=true := by decide +kernel
theorem derivedNumericRowProof532 : rootRowOK 532 cuts532=true :=
  (fast_root_rows_eq 532 cuts532) ▸ fastNumericRowProof532
def fastNumericRow532 : CheckedRow := ⟨certified532,derivedNumericRowProof532⟩
end Recovery1155
