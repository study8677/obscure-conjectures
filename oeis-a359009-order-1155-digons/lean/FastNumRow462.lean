import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow462
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof462 : fastRootRowOK 462 cuts462=true := by decide +kernel
theorem derivedNumericRowProof462 : rootRowOK 462 cuts462=true :=
  (fast_root_rows_eq 462 cuts462) ▸ fastNumericRowProof462
def fastNumericRow462 : CheckedRow := ⟨certified462,derivedNumericRowProof462⟩
end Recovery1155
