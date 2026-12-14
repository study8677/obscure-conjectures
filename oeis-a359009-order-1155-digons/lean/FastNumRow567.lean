import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow567
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof567 : fastRootRowOK 567 cuts567=true := by decide +kernel
theorem derivedNumericRowProof567 : rootRowOK 567 cuts567=true :=
  (fast_root_rows_eq 567 cuts567) ▸ fastNumericRowProof567
def fastNumericRow567 : CheckedRow := ⟨certified567,derivedNumericRowProof567⟩
end Recovery1155
