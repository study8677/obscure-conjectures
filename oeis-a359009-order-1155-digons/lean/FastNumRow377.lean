import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow377
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof377 : fastRootRowOK 377 cuts377=true := by decide +kernel
theorem derivedNumericRowProof377 : rootRowOK 377 cuts377=true :=
  (fast_root_rows_eq 377 cuts377) ▸ fastNumericRowProof377
def fastNumericRow377 : CheckedRow := ⟨certified377,derivedNumericRowProof377⟩
end Recovery1155
