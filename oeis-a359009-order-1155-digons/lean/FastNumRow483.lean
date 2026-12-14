import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow483
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof483 : fastRootRowOK 483 cuts483=true := by decide +kernel
theorem derivedNumericRowProof483 : rootRowOK 483 cuts483=true :=
  (fast_root_rows_eq 483 cuts483) ▸ fastNumericRowProof483
def fastNumericRow483 : CheckedRow := ⟨certified483,derivedNumericRowProof483⟩
end Recovery1155
