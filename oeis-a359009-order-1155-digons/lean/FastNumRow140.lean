import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow140
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof140 : fastRootRowOK 140 cuts140=true := by decide +kernel
theorem derivedNumericRowProof140 : rootRowOK 140 cuts140=true :=
  (fast_root_rows_eq 140 cuts140) ▸ fastNumericRowProof140
def fastNumericRow140 : CheckedRow := ⟨certified140,derivedNumericRowProof140⟩
end Recovery1155
