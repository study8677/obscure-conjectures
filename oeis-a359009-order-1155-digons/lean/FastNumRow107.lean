import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow107
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof107 : fastRootRowOK 107 cuts107=true := by decide +kernel
theorem derivedNumericRowProof107 : rootRowOK 107 cuts107=true :=
  (fast_root_rows_eq 107 cuts107) ▸ fastNumericRowProof107
def fastNumericRow107 : CheckedRow := ⟨certified107,derivedNumericRowProof107⟩
end Recovery1155
