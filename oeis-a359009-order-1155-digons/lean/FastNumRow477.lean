import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow477
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof477 : fastRootRowOK 477 cuts477=true := by decide +kernel
theorem derivedNumericRowProof477 : rootRowOK 477 cuts477=true :=
  (fast_root_rows_eq 477 cuts477) ▸ fastNumericRowProof477
def fastNumericRow477 : CheckedRow := ⟨certified477,derivedNumericRowProof477⟩
end Recovery1155
