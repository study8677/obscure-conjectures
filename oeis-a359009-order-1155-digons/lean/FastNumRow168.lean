import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow168
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof168 : fastRootRowOK 168 cuts168=true := by decide +kernel
theorem derivedNumericRowProof168 : rootRowOK 168 cuts168=true :=
  (fast_root_rows_eq 168 cuts168) ▸ fastNumericRowProof168
def fastNumericRow168 : CheckedRow := ⟨certified168,derivedNumericRowProof168⟩
end Recovery1155
