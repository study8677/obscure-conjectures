import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow106
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof106 : fastRootRowOK 106 cuts106=true := by decide +kernel
theorem derivedNumericRowProof106 : rootRowOK 106 cuts106=true :=
  (fast_root_rows_eq 106 cuts106) ▸ fastNumericRowProof106
def fastNumericRow106 : CheckedRow := ⟨certified106,derivedNumericRowProof106⟩
end Recovery1155
