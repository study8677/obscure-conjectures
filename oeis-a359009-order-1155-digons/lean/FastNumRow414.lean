import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow414
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof414 : fastRootRowOK 414 cuts414=true := by decide +kernel
theorem derivedNumericRowProof414 : rootRowOK 414 cuts414=true :=
  (fast_root_rows_eq 414 cuts414) ▸ fastNumericRowProof414
def fastNumericRow414 : CheckedRow := ⟨certified414,derivedNumericRowProof414⟩
end Recovery1155
