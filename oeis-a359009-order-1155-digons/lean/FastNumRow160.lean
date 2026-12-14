import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow160
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof160 : fastRootRowOK 160 cuts160=true := by decide +kernel
theorem derivedNumericRowProof160 : rootRowOK 160 cuts160=true :=
  (fast_root_rows_eq 160 cuts160) ▸ fastNumericRowProof160
def fastNumericRow160 : CheckedRow := ⟨certified160,derivedNumericRowProof160⟩
end Recovery1155
