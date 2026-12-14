import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow316
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof316 : fastRootRowOK 316 cuts316=true := by decide +kernel
theorem derivedNumericRowProof316 : rootRowOK 316 cuts316=true :=
  (fast_root_rows_eq 316 cuts316) ▸ fastNumericRowProof316
def fastNumericRow316 : CheckedRow := ⟨certified316,derivedNumericRowProof316⟩
end Recovery1155
