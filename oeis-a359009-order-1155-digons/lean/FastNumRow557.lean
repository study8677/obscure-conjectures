import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow557
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof557 : fastRootRowOK 557 cuts557=true := by decide +kernel
theorem derivedNumericRowProof557 : rootRowOK 557 cuts557=true :=
  (fast_root_rows_eq 557 cuts557) ▸ fastNumericRowProof557
def fastNumericRow557 : CheckedRow := ⟨certified557,derivedNumericRowProof557⟩
end Recovery1155
