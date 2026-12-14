import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow069
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof069 : fastRootRowOK 69 cuts069=true := by decide +kernel
theorem derivedNumericRowProof069 : rootRowOK 69 cuts069=true :=
  (fast_root_rows_eq 69 cuts069) ▸ fastNumericRowProof069
def fastNumericRow069 : CheckedRow := ⟨certified069,derivedNumericRowProof069⟩
end Recovery1155
