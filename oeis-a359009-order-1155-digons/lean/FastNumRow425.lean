import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow425
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof425 : fastRootRowOK 425 cuts425=true := by decide +kernel
theorem derivedNumericRowProof425 : rootRowOK 425 cuts425=true :=
  (fast_root_rows_eq 425 cuts425) ▸ fastNumericRowProof425
def fastNumericRow425 : CheckedRow := ⟨certified425,derivedNumericRowProof425⟩
end Recovery1155
