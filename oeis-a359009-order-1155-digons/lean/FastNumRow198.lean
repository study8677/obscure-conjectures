import NumericRowBase1155
import FastPhaseSound1155
import RecoveredRow198
namespace Recovery1155
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem fastNumericRowProof198 : fastRootRowOK 198 cuts198=true := by decide +kernel
theorem derivedNumericRowProof198 : rootRowOK 198 cuts198=true :=
  (fast_root_rows_eq 198 cuts198) ▸ fastNumericRowProof198
def fastNumericRow198 : CheckedRow := ⟨certified198,derivedNumericRowProof198⟩
end Recovery1155
