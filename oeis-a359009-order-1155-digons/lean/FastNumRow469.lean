import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow469
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof469 : fastRootRowOK 469 cuts469=true := by decide +kernel
theorem derivedNumericRowProof469 : rootRowOK 469 cuts469=true :=
  (fast_root_rows_eq 469 cuts469) ▸ fastNumericRowProof469
def fastNumericRow469 : CheckedRow := ⟨certified469,derivedNumericRowProof469⟩
end Recovery1155
