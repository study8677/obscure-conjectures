import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow393
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof393 : fastRootRowOK 393 cuts393=true := by decide +kernel
theorem derivedNumericRowProof393 : rootRowOK 393 cuts393=true :=
  (fast_root_rows_eq 393 cuts393) ▸ fastNumericRowProof393
def fastNumericRow393 : CheckedRow := ⟨certified393,derivedNumericRowProof393⟩
end Recovery1155
