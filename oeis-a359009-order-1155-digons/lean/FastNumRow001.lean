import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow001
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof001 : fastRootRowOK 1 cuts001=true := by decide +kernel
theorem derivedNumericRowProof001 : rootRowOK 1 cuts001=true :=
  (fast_root_rows_eq 1 cuts001) ▸ fastNumericRowProof001
def fastNumericRow001 : CheckedRow := ⟨certified001,derivedNumericRowProof001⟩
end Recovery1155
