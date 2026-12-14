import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow426
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof426 : fastRootRowOK 426 cuts426=true := by decide +kernel
theorem derivedNumericRowProof426 : rootRowOK 426 cuts426=true :=
  (fast_root_rows_eq 426 cuts426) ▸ fastNumericRowProof426
def fastNumericRow426 : CheckedRow := ⟨certified426,derivedNumericRowProof426⟩
end Recovery1155
