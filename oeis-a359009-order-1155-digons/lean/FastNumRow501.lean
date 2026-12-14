import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow501
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof501 : fastRootRowOK 501 cuts501=true := by decide +kernel
theorem derivedNumericRowProof501 : rootRowOK 501 cuts501=true :=
  (fast_root_rows_eq 501 cuts501) ▸ fastNumericRowProof501
def fastNumericRow501 : CheckedRow := ⟨certified501,derivedNumericRowProof501⟩
end Recovery1155
